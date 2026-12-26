module

public import Local.Setup
import Local.Lift
import Mathlib.Tactic

open scoped BigOperators

namespace LocalTriangles

noncomputable section
variable {V : Type} [Fintype V]

/-- Average over the six orderings. The three marginal equations and their
reversals are all required to get load one on each undirected edge. -/
private theorem symmetrize (A : V → V → Bool) (H : V → V → V → Bool)
    (ha : Simple A) (hh : Permitted A H) (f : V → V → V → ℝ)
    (hf : ∀ a b c, 0 ≤ f a b c)
    (hz : ∀ a b c, H a b c = false → f a b c = 0)
    (m₀ : ∀ a b, (∑ c, f a b c) = if A a b then 1 else 0)
    (m₁ : ∀ b c, (∑ a, f a b c) = if A b c then 1 else 0)
    (m₂ : ∀ c a, (∑ b, f a b c) = if A c a then 1 else 0) :
    Decomposes A H := by
  let w := fun a b c =>
    (f a b c + f b c a + f c a b + f b a c + f a c b + f c b a) / 6
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    unfold w
    linarith [hf a b c, hf b c a, hf c a b, hf b a c, hf a c b, hf c b a]
  · intro a b c h
    have h1 := (hh.1 a b c).symm.trans h
    have h2 := (hh.1 b c a).symm.trans h1
    have h3 := (hh.2.1 a b c).symm.trans h
    have h4 := (hh.1 b a c).symm.trans h3
    have h5 := (hh.1 a c b).symm.trans h4
    simp [w,hz _ _ _ h,hz _ _ _ h1,hz _ _ _ h2,hz _ _ _ h3,hz _ _ _ h4,hz _ _ _ h5]
  · intro a b c
    unfold w
    ring
  · intro a b c
    unfold w
    ring
  · intro a b
    unfold w
    rw [← Finset.sum_div]
    simp only [Finset.sum_add_distrib, m₀, m₁, m₂, ha.1 b a]
    ring

public theorem local_criterion (A : V → V → Bool) (H : V → V → V → Bool)
    (ha : Simple A) (hh : Permitted A H)
    (hk : ∀ a b, A a b = true →
      3 * completions H a b ≥ 2 * max (degree A a) (degree A b)) :
    Decomposes A H := by
  classical
  have bal : (Lift.model hh).Circulation (fun _ => 1) := by
    rintro ⟨i,a⟩
    rw [Lift.model_tail]
    have back : i+2+1=i := by fin_cases i <;> rfl
    have h := Lift.model_head hh (i+2) a
    rw [back] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro b _
    rw [ha.1 a b]
  have bounds (e : Lift.Arc A) :
      2 * (Lift.model hh).tailSum (fun _ => 1) ((Lift.model hh).tail e) ≤
        3 * (Nat.card ((Lift.model hh).Occ e) : ℝ) ∧
      2 * (Lift.model hh).tailSum (fun _ => 1) ((Lift.model hh).head e) ≤
        3 * (Nat.card ((Lift.model hh).Occ e) : ℝ) := by
    rcases e with ⟨⟨i,a,b⟩,he⟩
    rw [Lift.model_count]
    change 2 * (Lift.model hh).tailSum (fun _ => 1) (i,a) ≤ 3 * completions H a b ∧
      2 * (Lift.model hh).tailSum (fun _ => 1) (i+1,b) ≤ 3 * completions H a b
    rw [Lift.model_tail, Lift.model_tail]
    have h := hk a b he
    unfold degree at h
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) h,
      le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) h⟩
  obtain ⟨w,hw,hcov⟩ := (Lift.model hh).circulation_decomposition bal
    (fun e => (bounds e).1) (fun e => (bounds e).2)
  let f (a b c : V) := Lift.extendWeight w (![a,b,c] : Fin 3 → V)
  have s₀ (a b c : V) : Lift.place 0 a b c = ![a,b,c] := by
    funext j
    fin_cases j <;> rfl
  have s₁ (a b c : V) : Lift.place 1 b c a = ![a,b,c] := by
    funext j
    fin_cases j <;> rfl
  have s₂ (a b c : V) : Lift.place 2 c a b = ![a,b,c] := by
    funext j
    fin_cases j <;> rfl
  apply symmetrize A H ha hh f
  · intro a b c
    unfold f Lift.extendWeight
    split
    · exact hw _
    · exact le_rfl
  · intro a b c h
    unfold f Lift.extendWeight
    split
    · rename_i ht
      have he : H a b c = true := ht 0
      simp [he] at h
    · rfl
  · intro a b
    simpa only [s₀,f] using Lift.marginal hh w hcov 0 a b
  · intro b c
    simpa only [s₁,f] using Lift.marginal hh w hcov 1 b c
  · intro c a
    simpa only [s₂,f] using Lift.marginal hh w hcov 2 c a

end

end LocalTriangles
