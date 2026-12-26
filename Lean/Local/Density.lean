module

public import Local.Criterion
import Mathlib.Tactic

open scoped BigOperators

namespace LocalTriangles

noncomputable section
variable {V : Type} [Fintype V]

private theorem common_lower (A : V → V → Bool) (a b : V) :
    degree A a + degree A b - Fintype.card V ≤
      ∑ z, (if A a z && A b z then 1 else 0 : ℝ) := by
  calc
    _ = ∑ z, ((if A a z then 1 else 0 : ℝ) + (if A b z then 1 else 0 : ℝ) - 1) := by
      simp [degree, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun z _ => by cases A a z <;> cases A b z <;> norm_num

/-- The nonnegativity assumptions match the paper. The calculation below
only needs the degree bound, the missing-codegree bound and the region inequality. -/
public theorem density_region (A : V → V → Bool) (H : V → V → V → Bool)
    (ha : Simple A) (hh : Permitted A H)
    (d₁ d₂ : ℝ) (_hd₁ : 0 ≤ d₁) (_hd₂ : 0 ≤ d₂) (hregion : 4*d₁ + 3*d₂ ≤ 1)
    (hd : ∀ a, (1-d₁) * Fintype.card V ≤ degree A a)
    (hm : ∀ a b, A a b = true → missing A H a b ≤ d₂ * Fintype.card V) :
    Decomposes A H := by
  apply local_criterion A H ha hh
  intro a b he
  have h := hm a b he
  unfold missing at h
  have hr := mul_le_mul_of_nonneg_right hregion
    (show 0 ≤ (Fintype.card V : ℝ) by positivity)
  have hc := common_lower A a b
  rcases le_total (degree A a) (degree A b) with hab | hba
  · rw [max_eq_right hab]
    linarith [hd a, hd b]
  · rw [max_eq_left hba]
    linarith [hd a, hd b]

public theorem fractional_nash_williams (A : V → V → Bool) (ha : Simple A)
    (hd : ∀ a, 3 * (Fintype.card V : ℝ) ≤ 4 * degree A a) :
    Decomposes A (allTriangles A) := by
  have hh : Permitted A (allTriangles A) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b z
      unfold allTriangles
      cases A a b <;> cases A b z <;> cases A z a <;> rfl
    · intro a b z
      unfold allTriangles
      rw [ha.1 b a, ha.1 a z, ha.1 z b]
      cases A a b <;> cases A b z <;> cases A z a <;> rfl
    · intro a b z h
      simp only [allTriangles, Bool.and_eq_true] at h
      exact h.1.1
  apply density_region A (allTriangles A) ha hh (1/4) 0
    (by norm_num) (by norm_num) (by norm_num)
  · intro a
    linarith [hd a]
  · intro a b he
    have eq : completions (allTriangles A) a b =
        ∑ z, (if A a z && A b z then 1 else 0 : ℝ) := by
      unfold completions
      apply Finset.sum_congr rfl
      intro z _
      unfold allTriangles
      rw [he, ha.1 z a]
      cases A a z <;> cases A b z <;> rfl
    simp [missing, eq]

end

end LocalTriangles
