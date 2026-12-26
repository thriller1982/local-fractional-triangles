module

public import Local.Setup
public import Tripartite.CirculationProof
import Mathlib.Tactic

open scoped BigOperators
open FractionalTripartite FractionalTripartite.DirectedTriangles

namespace LocalTriangles.Lift

noncomputable section
open Classical
variable {V : Type} [Fintype V] {A : V → V → Bool} {H : V → V → V → Bool}

/-- Each ordered edge has a copy at each of the three cyclic positions. -/
public abbrev Arc (A : V → V → Bool) :=
  {e : Fin 3 × V × V // A e.2.1 e.2.2 = true}

@[expose] public def Valid (H : V → V → V → Bool) (t : Fin 3 → V) : Prop :=
  ∀ i, H (t i) (t (i+1)) (t (i+2)) = true

public abbrev Face (H : V → V → V → Bool) :=
  {t : Fin 3 → V // Valid H t}

private theorem fin3_ext_from_cyclic {B : Type} (f g : Fin 3 → B) (i : Fin 3)
    (h0 : f i = g i) (h1 : f (i+1) = g (i+1)) (h2 : f (i+2) = g (i+2)) :
    f = g := by
  funext j
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | exact h2

@[expose] public def model (hh : Permitted A H) :
    DirectedTriangles (Fin 3 × V) (Arc A) (Face H) where
  tail e := (e.val.1,e.val.2.1)
  head e := (e.val.1+1,e.val.2.2)
  vertex t i := (i,t.val i)
  vertex_injective t _ _ h := congrArg Prod.fst h
  edge t i := ⟨(i,t.val i,t.val (i+1)), hh.2.2 _ _ _ (t.property i)⟩
  edge_injective t _ _ h := congrArg (fun e : Arc A => e.val.1) h
  tail_edge _ _ := rfl
  head_edge _ _ := rfl
  completionUnique := by
    rintro e ⟨t,i⟩ ht ⟨u,j⟩ hu h
    have he := ht.trans hu.symm
    have hij : i=j := congrArg (fun e : Arc A => e.val.1) he
    subst j
    have h1 : t.val i = u.val i := congrArg (fun e : Arc A => e.val.2.1) he
    have h2 : t.val (i+1) = u.val (i+1) := congrArg (fun e : Arc A => e.val.2.2) he
    have h3 : t.val (i+2) = u.val (i+2) := congrArg Prod.snd h
    have : t=u := Subtype.ext (fin3_ext_from_cyclic _ _ i h1 h2 h3)
    subst u
    rfl

@[expose] public def place (i : Fin 3) (a b c : V) (j : Fin 3) : V :=
  if j=i then a else if j=i+1 then b else c

omit [Fintype V] in
@[simp] public theorem place_zero (i : Fin 3) (a b c : V) :
    place i a b c i = a := by simp [place]

omit [Fintype V] in
@[simp] public theorem place_one (i : Fin 3) (a b c : V) :
    place i a b c (i+1) = b := by fin_cases i <;> simp [place]

omit [Fintype V] in
@[simp] public theorem place_two (i : Fin 3) (a b c : V) :
    place i a b c (i+2) = c := by fin_cases i <;> simp [place]

omit [Fintype V] in
private theorem valid_place (hh : Permitted A H) (i : Fin 3) (a b c : V) :
    Valid H (place i a b c) ↔ H a b c = true := by
  constructor
  · intro h
    simpa using h i
  · intro h j
    have h1 : H b c a = true := (hh.1 a b c).symm.trans h
    have h2 : H c a b = true := (hh.1 b c a).symm.trans h1
    fin_cases i <;> fin_cases j <;> first | exact h | exact h1 | exact h2

private def completionEquiv (hh : Permitted A H) (e : Arc A) :
    (model hh).Occ e ≃ {c : V // H e.val.2.1 e.val.2.2 c = true} := by
  let ⟨⟨i,a,b⟩,he⟩ := e
  refine {
    toFun := ?_
    invFun := ?_
    left_inv := ?_
    right_inv := ?_
  }
  · intro p
    refine ⟨p.val.1.val (i+2), ?_⟩
    rcases p with ⟨⟨t,j⟩,hj⟩
    have hj' : j=i := congrArg (fun e : Arc A => e.val.1) hj
    subst j
    have ha : t.val i=a := congrArg (fun e : Arc A => e.val.2.1) hj
    have hb : t.val (i+1)=b := congrArg (fun e : Arc A => e.val.2.2) hj
    simpa only [ha, hb] using t.property i
  · rintro ⟨c,hc⟩
    refine ⟨(⟨place i a b c,(valid_place hh i a b c).2 hc⟩,i),Subtype.ext ?_⟩
    simp [model]
  · rintro ⟨⟨t,j⟩,hj⟩
    have hj' : j=i := congrArg (fun e : Arc A => e.val.1) hj
    subst j
    have ha : t.val i=a := congrArg (fun e : Arc A => e.val.2.1) hj
    have hb : t.val (i+1)=b := congrArg (fun e : Arc A => e.val.2.2) hj
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change place i a b (t.val (i+2)) = t.val
      apply fin3_ext_from_cyclic _ _ i
      · simpa using ha.symm
      · simpa using hb.symm
      · exact place_two i a b _
    · rfl
  · intro c
    apply Subtype.ext
    exact place_two i a b c.val

public theorem model_count (hh : Permitted A H) (e : Arc A) :
    (Nat.card ((model hh).Occ e) : ℝ) = completions H e.val.2.1 e.val.2.2 := by
  rw [Nat.card_congr (completionEquiv hh e), Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  unfold completions
  apply Finset.sum_congr rfl
  intro c _
  cases H e.val.2.1 e.val.2.2 c <;> norm_num

public theorem model_tail (hh : Permitted A H)
    (i : Fin 3) (a : V) :
    (model hh).tailSum (fun _ => 1) (i,a) =
      ∑ b, (if A a b then 1 else 0 : ℝ) := by
  unfold tailSum
  trans (∑ e : Arc A, if (e.val.1,e.val.2.1) = (i,a) then (1:ℝ) else 0)
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : (e.val.1,e.val.2.1) = (i,a) <;> simp [model, h]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun e : Fin 3 × V × V =>
    A e.2.1 e.2.2 = true)) (by simp) (fun e => if (e.1,e.2.1) = (i,a) then (1:ℝ) else 0)]
  rw [Finset.sum_filter]
  simp only [Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin 3, if j=i then ∑ b : V, if A a b then (1:ℝ) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j
        simp only [true_and, ite_true]
        calc
          _ = ∑ z : V, if z=a then ∑ b : V, if A a b then (1:ℝ) else 0 else 0 := by
            apply Finset.sum_congr rfl
            intro z _
            by_cases hz : z=a
            · subst z
              simp
            · simp [hz]
          _ = _ := by simp
      · simp [hj]
    _ = _ := by simp

public theorem model_head (hh : Permitted A H)
    (i : Fin 3) (a : V) :
    (model hh).headSum (fun _ => 1) (i+1,a) =
      ∑ b, (if A b a then 1 else 0 : ℝ) := by
  unfold headSum
  trans (∑ e : Arc A, if (e.val.1+1,e.val.2.2) = (i+1,a) then (1:ℝ) else 0)
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : (e.val.1+1,e.val.2.2) = (i+1,a) <;> simp [model, h]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun e : Fin 3 × V × V =>
    A e.2.1 e.2.2 = true)) (by simp) (fun e => if (e.1+1,e.2.2) = (i+1,a) then (1:ℝ) else 0)]
  rw [Finset.sum_filter]
  simp only [Prod.mk.injEq, add_right_cancel_iff]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin 3, if j=i then ∑ b : V, if A b a then (1:ℝ) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j
        simp only [true_and, ite_true]
        apply Finset.sum_congr rfl
        intro b _
        calc
          _ = ∑ z : V, if z=a then (if A b z then (1:ℝ) else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro z _
            by_cases hz : z=a <;> simp [hz]
          _ = _ := by simp
      · simp [hj]
    _ = _ := by simp

@[expose] public def extendWeight (w : Face H → ℝ) (t : Fin 3 → V) : ℝ :=
  if h : Valid H t then w ⟨t,h⟩ else 0

public theorem marginal (hh : Permitted A H) (w : Face H → ℝ)
    (cover : ∀ e, (model hh).edgeLoad w e = 1)
    (i : Fin 3) (a b : V) :
    (∑ c, extendWeight w (place i a b c)) = if A a b then 1 else 0 := by
  let : DecidableEq (Arc A) := Classical.decEq _
  by_cases he : A a b = true
  · rw [ite_eq_left he]
    let e : Arc A := ⟨(i,a,b),he⟩
    rw [← cover e, edgeLoad_occ]
    refine Eq.trans ?_ (Fintype.sum_equiv (completionEquiv hh e) (fun p => w p.val.1)
      (fun c => extendWeight w (place i a b c.val)) (fun p => by
      have h := (completionEquiv hh e).left_inv p
      have hp := congrArg (fun u : (model hh).Occ e => w u.val.1) h.symm
      have hq := ((completionEquiv hh e).symm ((completionEquiv hh e) p)).val.1.property
      have hq' : Valid H (place i a b ((completionEquiv hh e) p).val) := hq
      rw [extendWeight, dite_eq_left hq']
      exact hp)).symm
    rw [← Finset.sum_subtype (Finset.univ.filter (fun c : V => H a b c = true))
      (by simp [e]) (fun c => extendWeight w (place i a b c)), Finset.sum_filter]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : H a b c = true
    · simp [hc]
    · have hn := mt (valid_place hh i a b c).1 hc
      simp [hc, extendWeight, hn]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro c _
    have hn : ¬ Valid H (place i a b c) :=
      fun h => he (hh.2.2 _ _ _ ((valid_place hh i a b c).1 h))
    simp [extendWeight, hn]

end

end LocalTriangles.Lift
