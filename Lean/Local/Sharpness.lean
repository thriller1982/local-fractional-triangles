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

/-- Characterization on both sides of the infimum, without asserting endpoint feasibility. -/
public theorem fractional_sts_threshold (ε c : ℝ) (he : 0 ≤ ε) (_he' : ε < 1)
    (hne : c ≠ 2 / 3) :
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
    have hpos : 0 < 2 - 3*c := by have := lt_of_le_of_ne hc hne; linarith
    obtain ⟨k,hk⟩ := exists_nat_gt ((2 - 2*c) / (2 - 3*c))
    let q := k + N + 2
    have hlarge : (k : ℝ) ≤ q := by exact_mod_cast (show k ≤ q by unfold q; omega)
    have hslack := (div_lt_iff₀ hpos).mp (lt_of_lt_of_le hk hlarge)
    have hq : 2 ≤ q := by unfold q; omega
    have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hcard : Fintype.card (Point q) = 3 * q := by simp [Point]
    have hsize : N ≤ Fintype.card (Point q) := by rw [hcard]; unfold q; omega
    apply no_lee hq
    apply hN (Point q) hsize adj lee (simple_adj q) (valid_lee q)
    · intro a b hab
      by_contra! hn
      have hz : completions lee a b = 0 := by
        unfold completions
        apply Finset.sum_eq_zero
        intro z _
        simp [hn z]
      linarith [lee_lower a b hab]
    · intro a
      rw [point_degree, hcard]
      push_cast
      nlinarith [mul_nonneg he (show 0 ≤ 3 * (q : ℝ) - 1 by linarith)]
    · intro a b hab
      rw [hcard]
      push_cast
      linarith [lee_lower a b hab]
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

end

end LocalTriangles
