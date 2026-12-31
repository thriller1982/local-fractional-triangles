module

public import Local.Criterion
import Mathlib.Tactic

open scoped BigOperators

namespace LocalTriangles

noncomputable section

/- Lee's construction, as used in the sharpness section of the paper.
Vertices are labelled by their class and their index within that class. -/
private abbrev Point (q : ℕ) := Fin 3 × Fin q
variable {q : ℕ}

private def adj (a b : Point q) : Bool := decide (a ≠ b)

private def lee (a b z : Point q) : Bool :=
  decide (a ≠ b ∧ b ≠ z ∧ z ≠ a ∧ (a.1 = b.1 ∨ b.1 = z.1 ∨ z.1 = a.1))

private theorem simple_adj (q : ℕ) : Simple (adj (q := q)) := by
  constructor
  · intro a b
    simp [adj, ne_comm]
  · intro a
    simp [adj]

private theorem valid_lee (q : ℕ) : Permitted (adj (q := q)) lee := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b z
    apply Bool.eq_iff_iff.mpr
    simp only [lee, decide_eq_true_eq]
    grind
  · intro a b z
    apply Bool.eq_iff_iff.mpr
    simp only [lee, decide_eq_true_eq]
    grind
  · intro a b z h
    simp only [lee, decide_eq_true_eq] at h
    exact decide_eq_true h.1

private theorem one_class (q : ℕ) (i : Fin 3) :
    (∑ z : Point q, if z.1 = i then (1 : ℝ) else 0) = q := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private theorem point_degree (a : Point q) : degree adj a = 3*(q : ℝ) - 1 := by
  calc
    _ = ∑ z : Point q, ((1 : ℝ) - if z = a then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : z = a
      · simp [adj,h]
      · simp [adj,h,Ne.symm h]
    _ = _ := by simp [Finset.sum_sub_distrib, Point]

/-- Count two distinct classes, subtracting the two endpoints. For a
within-class edge, choose any other class as the second one. -/
private theorem lee_lower (a b : Point q) (he : adj a b = true) :
    2*(q : ℝ) - 2 ≤ completions lee a b := by
  have hab : a ≠ b := of_decide_eq_true he
  obtain ⟨i,hi,hb⟩ : ∃ i : Fin 3, i ≠ a.1 ∧ (i = b.1 ∨ a.1 = b.1) := by
    by_cases h : a.1 = b.1
    · have hn : ∀ x : Fin 3, x+1 ≠ x := by decide
      exact ⟨a.1+1, hn _, Or.inr h⟩
    · exact ⟨b.1, Ne.symm h, Or.inl rfl⟩
  calc
    _ = ∑ z : Point q, ((if z.1 = a.1 then (1 : ℝ) else 0) +
        (if z.1 = i then 1 else 0) - (if z = a then 1 else 0) -
        (if z = b then 1 else 0)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        one_class, one_class]
      simp
      ring
    _ ≤ _ := by
      unfold completions
      apply Finset.sum_le_sum
      intro z _
      have bound : (if z.1 = a.1 then (1 : ℝ) else 0) +
          (if z.1 = i then 1 else 0) ≤ 1 := by
        split_ifs <;> norm_num
        grind
      by_cases h : lee a b z = true
      · rw [ite_eq_left h]
        split_ifs at bound ⊢ <;> linarith
      · rw [ite_eq_right h]
        by_cases hza : z = a
        · rw [ite_eq_left hza]
          split_ifs at bound ⊢ <;> linarith
        by_cases hzb : z = b
        · rw [ite_eq_left hzb]
          split_ifs at bound ⊢ <;> linarith
        have hno : z.1 ≠ a.1 ∧ z.1 ≠ i := by
          simp only [lee, decide_eq_true_eq] at h
          grind
        simp [hno.1,hno.2,hza,hzb]

/-- Each permitted triangle contains an internal edge. The three charges
therefore sum to at most zero, while the incident charge at a vertex is two. -/
private def charge (a b : Point q) : ℝ := if b.1 = a.1 then -2 else 1

private theorem charge_row (a : Point q) :
    (∑ b, charge a b * (if adj a b then 1 else 0 : ℝ)) = 2 := by
  calc
    _ = ∑ b : Point q, ((1 : ℝ) - 3*(if b.1 = a.1 then 1 else 0) +
        2*(if b = a then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : b = a
      · subst b
        norm_num [charge, adj]
      · have hab : a ≠ b := Ne.symm h
        by_cases hs : b.1 = a.1 <;> norm_num [charge, adj, h, hab, hs]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, one_class]
      simp [Point]

private theorem no_lee (hq : 2 ≤ q) : ¬ Decomposes (adj (q := q)) lee := by
  rintro ⟨w,hw,hz,hrot,_,hcover⟩
  let F := ∑ a : Point q, ∑ b, charge a b * (if adj a b then 1 else 0 : ℝ)
  have hF : 0 < F := by
    simp only [F, charge_row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hq' : 0 < q := by omega
    simp only [Point, Fintype.card_prod, Fintype.card_fin]
    positivity
  have h₁ : (∑ a, ∑ b, ∑ z, charge a b * w a b z) = F := by
    simp only [← Finset.mul_sum, hcover, F]
  have h₂ : (∑ a, ∑ b, ∑ z, charge b z * w a b z) = F := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum, ← hcover b z]
    apply congrArg (fun x : ℝ => charge b z * x)
    exact Finset.sum_congr rfl fun a _ => hrot a b z
  have h₃ : (∑ a, ∑ b, ∑ z, charge z a * w a b z) = F := by
    conv_lhs =>
      arg 2; intro a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum, ← hcover z a]
    apply congrArg (fun x : ℝ => charge z a * x)
    exact Finset.sum_congr rfl fun b _ => (hrot z a b).symm
  have hn : (∑ a, ∑ b, ∑ z, (charge a b + charge b z + charge z a)*w a b z) ≤ 0 := by
    refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ =>
      Finset.sum_nonpos fun z _ => ?_
    cases h : lee a b z with
    | false => simp [hz a b z h]
    | true =>
      apply mul_nonpos_of_nonpos_of_nonneg _ (hw a b z)
      simp only [lee, decide_eq_true_eq] at h
      unfold charge
      split_ifs <;> norm_num
      grind
  simp only [add_mul, Finset.sum_add_distrib, h₁, h₂, h₃] at hn
  linarith

public theorem factor_sharp (r : ℝ) (hr : r < 2/3) (N : ℕ) :
    ∃ q : ℕ, 2 ≤ q ∧ N ≤ 3*q ∧
      ∃ (A : (Fin 3 × Fin q) → (Fin 3 × Fin q) → Bool)
        (H : (Fin 3 × Fin q) → (Fin 3 × Fin q) → (Fin 3 × Fin q) → Bool),
        Simple A ∧ Permitted A H ∧
        (∀ a b, A a b = true →
          r * max (degree A a) (degree A b) ≤ completions H a b) ∧
        ¬ Decomposes A H := by
  have hpos : 0 < 2 - 3*r := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((2-r)/(2-3*r))
  let q := k + N + 2
  have hq : 2 ≤ q := by unfold q; omega
  have hle : (k : ℝ) ≤ q := by exact_mod_cast (show k ≤ q by unfold q; omega)
  have hh := (div_lt_iff₀ hpos).mp (lt_of_lt_of_le hk hle)
  refine ⟨q,hq,by unfold q; omega,adj,lee,simple_adj q,valid_lee q,?_,no_lee hq⟩
  intro a b he
  rw [point_degree,point_degree,max_self]
  linarith [lee_lower a b he]

private def full {V : Type} [DecidableEq V] (a b : V) : Bool := decide (a ≠ b)

private theorem full_simple (V : Type) [Fintype V] [DecidableEq V] :
    Simple (full (V := V)) := by
  constructor
  · intro a b
    simp [full, ne_comm]
  · intro a
    simp [full]

private theorem full_deg {V : Type} [Fintype V] [DecidableEq V] (a : V) :
    degree full a = (Fintype.card V : ℝ) - 1 := by
  calc
    _ = ∑ z : V, ((1 : ℝ) - if z = a then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : z = a
      · simp [full,h]
      · simp [full,h,Ne.symm h]
    _ = _ := by simp [Finset.sum_sub_distrib]

private theorem certificate {V : Type} [Fintype V] [DecidableEq V]
    (H : V → V → V → Bool) (cost : V → V → ℝ)
    (ht : ∀ a b z, H a b z = true → cost a b + cost b z + cost z a ≤ 0)
    (hf : 0 < ∑ a, ∑ b, cost a b * (if full a b then 1 else 0 : ℝ)) :
    ¬ Decomposes full H := by
  rintro ⟨w,hw,hz,hrot,_,hcover⟩
  let F := ∑ a, ∑ b, cost a b * (if full a b then 1 else 0 : ℝ)
  have hF : 0 < F := hf
  have h₁ : (∑ a, ∑ b, ∑ z, cost a b * w a b z) = F := by
    simp only [← Finset.mul_sum, hcover, F]
  have h₂ : (∑ a, ∑ b, ∑ z, cost b z * w a b z) = F := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum, ← hcover b z]
    apply congrArg (fun x : ℝ => cost b z * x)
    exact Finset.sum_congr rfl fun a _ => hrot a b z
  have h₃ : (∑ a, ∑ b, ∑ z, cost z a * w a b z) = F := by
    conv_lhs =>
      arg 2; intro a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum, ← hcover z a]
    apply congrArg (fun x : ℝ => cost z a * x)
    exact Finset.sum_congr rfl fun b _ => (hrot z a b).symm
  have hn : (∑ a, ∑ b, ∑ z, (cost a b + cost b z + cost z a)*w a b z) ≤ 0 := by
    refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ =>
      Finset.sum_nonpos fun z _ => ?_
    cases h : H a b z with
    | false => simp [hz a b z h]

    | true => exact mul_nonpos_of_nonpos_of_nonneg (ht a b z h) (hw a b z)
  simp only [add_mul, Finset.sum_add_distrib, h₁, h₂, h₃] at hn
  linarith

private abbrev Extended (q s : ℕ) := Sum (Point q) (Fin s)
variable {s : ℕ}

private def extH (a b z : Extended q s) : Bool :=
  match a,b,z with
  | .inl x,.inl y,.inl t => lee x y t
  | _,_,_ => decide (a ≠ b ∧ b ≠ z ∧ z ≠ a)

private def extCost (a b : Extended q s) : ℝ :=
  match a,b with
  | .inl x,.inl y => 2 * charge x y
  | .inr _,.inr _ => 2
  | _,_ => -1

private theorem ext_valid (q s : ℕ) :
    Permitted (full (V := Extended q s)) extH := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b z
    apply Bool.eq_iff_iff.mpr
    cases a <;> cases b <;> cases z <;> simp [extH,lee] <;> grind
  · intro a b z
    apply Bool.eq_iff_iff.mpr
    cases a <;> cases b <;> cases z <;> simp [extH,lee] <;> grind
  · intro a b z h
    cases a <;> cases b <;> cases z <;> simp [extH,lee,full] at * <;> grind

private theorem ext_lower (a b : Extended q s) (hab : full a b = true) :
    2*(q : ℝ) - 2 + s ≤ completions extH a b := by
  by_cases ho : ∃ x y : Point q, a = .inl x ∧ b = .inl y
  · obtain ⟨x,y,rfl,rfl⟩ := ho
    have hxy : x ≠ y := by simpa [full] using hab
    have hl := lee_lower x y (by simpa [adj] using hxy)
    unfold completions
    rw [Fintype.sum_sum_type]
    have eq : (∑ i : Fin s, if extH (.inl x) (.inl y) (.inr i) then (1 : ℝ) else 0) = s := by
      simp [extH,hxy]
    rw [eq]
    exact add_le_add hl le_rfl
  have hn : a ≠ b := of_decide_eq_true hab
  have eq : completions extH a b = degree full a - 1 := by
    unfold completions degree
    conv_rhs => rhs; rw [← show (∑ z, if z = b then (1 : ℝ) else 0) = 1 by simp]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    have eqH : extH a b z = decide (a ≠ b ∧ b ≠ z ∧ z ≠ a) := by
      cases a <;> cases b <;> simp [extH] at *
    rw [eqH]
    by_cases h : z = b
    · simp [h,full,hn]
    · simp [full,h,Ne.symm h,hn,ne_comm]
  rw [eq,full_deg]
  simp [Extended,Point]
  linarith [Nat.cast_nonneg (α := ℝ) q]

private theorem row_sub {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) (a : V) :
    (∑ b, f b * (if full a b then 1 else 0 : ℝ)) = (∑ b, f b) - f a := by
  conv_rhs => rhs; rw [← show (∑ b, if b = a then f a else 0) = f a by simp]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : b = a
  · simp [h,full]
  · simp [full,h,Ne.symm h]

set_option linter.unusedTactic false in
private theorem ext_no (hq : 1 ≤ q) (hs : s ≤ 2) :
    ¬ Decomposes (full (V := Extended q s)) extH := by
  apply certificate extH extCost
  · intro a b z h
    cases a <;> cases b <;> cases z <;> simp [extH,lee] at h <;>
      norm_num [extCost,charge] <;> first | (split_ifs <;> norm_num <;> grind) | omega
  · have old (x : Point q) :
        (∑ b : Extended q s, extCost (.inl x) b * (if full (.inl x) b then 1 else 0 : ℝ))
          = 4 - (s : ℝ) := by
      rw [Fintype.sum_sum_type]
      have hr := charge_row x
      simp [adj] at hr
      simp [extCost,full]
      have h := congrArg (fun u : ℝ => 2*u) hr
      simp only [Finset.mul_sum,mul_ite,mul_zero] at h
      linarith
    have newrow (i : Fin s) :
        (∑ b : Extended q s, extCost (.inr i) b * (if full (.inr i) b then 1 else 0 : ℝ))
          = -3*(q : ℝ) + 2*s - 2 := by
      rw [row_sub, Fintype.sum_sum_type]
      simp [extCost, Point]
      ring
    rw [Fintype.sum_sum_type]
    simp only [old,newrow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    simp only [Point,Fintype.card_prod,Fintype.card_fin]
    push_cast
    interval_cases s <;> norm_num <;> linarith

/-- The endpoint fails even with complete shadow. -/
public theorem fractional_sts_threshold (ε c : ℝ) (he : 0 ≤ ε) (_he' : ε < 1) :
    (∃ N : ℕ, ∀ (W : Type) [Fintype W], N ≤ Fintype.card W →
      ∀ (A : W → W → Bool) (H : W → W → W → Bool),
      Simple A → Permitted A H →
      (∀ a b, A a b = true → ∃ z, H a b z = true) →
      (∀ a, (1 - ε) * ((Fintype.card W : ℝ) - 1) ≤ degree A a) →
      (∀ a b, A a b = true → c * ((Fintype.card W : ℝ) - 2) ≤ completions H a b) →
      Decomposes A H) ↔ 2 / 3 < c := by
  constructor
  · rintro ⟨N, hN⟩
    by_contra! hc
    let q := N + 2
    have hq : 1 ≤ q := by unfold q; omega
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hcard : Fintype.card (Extended q 2) = 3*q+2 := by simp [Extended,Point]
    have hsize : N ≤ Fintype.card (Extended q 2) := by rw [hcard]; unfold q; omega
    apply ext_no hq (le_refl 2)
    apply hN (Extended q 2) hsize full extH (full_simple _) (ext_valid q 2)
    · intro a b hab
      by_contra! hn
      have hz : completions extH a b = 0 := by
        unfold completions
        apply Finset.sum_eq_zero
        intro z _
        simp [hn z]
      have hl := ext_lower a b hab
      push_cast at hl
      linarith
    · intro a
      rw [full_deg,hcard]
      push_cast
      nlinarith [mul_nonneg he (show 0 ≤ 3 * (q : ℝ) + 2 - 1 by linarith)]
    · intro a b hab
      rw [hcard]
      have hl := ext_lower a b hab
      push_cast at hl ⊢
      nlinarith [mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ q by linarith)]
  · intro hc
    have hp : 0 < 3*c - 2 := by linarith
    obtain ⟨N,hN⟩ := exists_nat_gt (6*c / (3*c - 2))
    refine ⟨N, ?_⟩
    intro W inst hsize A H ha hh _ _ hk
    have hn : (N : ℝ) ≤ Fintype.card W := by exact_mod_cast hsize
    have h := (div_lt_iff₀ hp).mp (lt_of_lt_of_le hN hn)
    have hd (a : W) : degree A a ≤ (Fintype.card W : ℝ) := by
      calc
        _ ≤ ∑ _z : W, (1 : ℝ) := by
          unfold degree
          exact Finset.sum_le_sum fun z _ => by cases A a z <;> norm_num
        _ = _ := by simp
    apply local_criterion A H ha hh
    intro a b hab
    linarith [hk a b hab, max_le (hd a) (hd b)]

private def side (a : Fin 6) : Bool := decide (a.val < 3)

private def sixH (a b z : Fin 6) : Bool :=
  decide (a ≠ b ∧ b ≠ z ∧ z ≠ a ∧ ¬ (side a = side b ∧ side b = side z))

private def sixCost (a b : Fin 6) : ℝ := if side a = side b then 2 else -1

private theorem six_valid : Permitted (full (V := Fin 6)) sixH := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b z
    apply Bool.eq_iff_iff.mpr
    simp only [sixH,decide_eq_true_eq]
    grind
  · intro a b z
    apply Bool.eq_iff_iff.mpr
    simp only [sixH,decide_eq_true_eq]
    grind
  · intro a b z h
    simp only [sixH,decide_eq_true_eq] at h
    exact decide_eq_true h.1

set_option maxHeartbeats 2000000 in
private theorem six_lower (a b : Fin 6) (hab : full a b = true) :
    3 ≤ completions sixH a b := by
  have h : ∀ x y : Fin 6, full x y = true →
      3 ≤ ∑ z : Fin 6, if sixH x y z then (1 : ℕ) else 0 := by
    simp only [Fin.sum_univ_succ]
    decide
  unfold completions
  exact_mod_cast h a b hab

private theorem six_no : ¬ Decomposes (full (V := Fin 6)) sixH := by
  apply certificate sixH sixCost
  · intro a b z h
    simp only [sixH,decide_eq_true_eq] at h
    unfold sixCost
    split_ifs <;> norm_num <;> grind
  · have hr (a : Fin 6) :
        (∑ b, sixCost a b * (if full a b then 1 else 0 : ℝ)) = 1 := by
      rw [row_sub]
      have hd : sixCost a a = 2 := by simp [sixCost]
      rw [hd,Fin.sum_univ_succ]
      unfold sixCost
      cases side a <;> norm_num [Fin.sum_univ_succ,side]
    simp only [hr]
    norm_num

public theorem finite_sts_upper {W : Type} [Fintype W]
    (A : W → W → Bool) (H : W → W → W → Bool)
    (ha : Simple A) (hh : Permitted A H)
    (hk : ∀ a b, A a b = true →
      2 * ((Fintype.card W : ℝ) - 1) ≤ 3 * completions H a b) :
    Decomposes A H := by
  classical
  have hd (a : W) : degree A a ≤ (Fintype.card W : ℝ) - 1 := by
    rw [← full_deg a]
    unfold degree
    apply Finset.sum_le_sum
    intro z _
    by_cases h : a = z
    · subst z
      simp [ha.2,full]
    · cases A a z <;> simp [full,h]
  apply local_criterion A H ha hh
  intro a b hab
  linarith [hk a b hab,max_le (hd a) (hd b)]

public theorem finite_sts_lower (q s : ℕ) (hq : 1 ≤ q) (hs : s ≤ 2) (_hn : 4 ≤ 3*q+s) :
    ∃ (W : Type) (inst : Fintype W), letI := inst
      Fintype.card W = 3*q+s ∧
      ∃ (A : W → W → Bool) (H : W → W → W → Bool),
        Simple A ∧ Permitted A H ∧ (∀ a b, A a b = true ↔ a ≠ b) ∧
        (∀ a b, A a b = true → 2*(q : ℝ)-2+s ≤ completions H a b) ∧
        ¬ Decomposes A H := by
  refine ⟨Extended q s, inferInstance, by simp [Extended,Point], full, extH,
    full_simple _, ext_valid q s, ?_, fun a b h => ext_lower a b h, ext_no hq hs⟩
  intro a b
  simp [full]

public theorem finite_sts_six :
    ∃ (A : Fin 6 → Fin 6 → Bool) (H : Fin 6 → Fin 6 → Fin 6 → Bool),
      Simple A ∧ Permitted A H ∧ (∀ a b, A a b = true ↔ a ≠ b) ∧
      (∀ a b, A a b = true → 3 ≤ completions H a b) ∧ ¬ Decomposes A H := by
  exact ⟨full,sixH,full_simple _,six_valid,by simp [full],six_lower,six_no⟩

end

end LocalTriangles
