module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace LocalTriangles

noncomputable section
variable {V : Type} [Fintype V]

/-- An undirected, loopless graph on a finite vertex type. -/
@[expose] public def Simple (A : V → V → Bool) : Prop :=
  (∀ a b, A a b = A b a) ∧ ∀ a, A a a = false

/-- Cyclic rotation and the first transposition generate all permutations.
The last condition, applied in each rotation, requires all three edges. -/
@[expose] public def Permitted (A : V → V → Bool) (H : V → V → V → Bool) : Prop :=
  (∀ a b c, H a b c = H b c a) ∧ (∀ a b c, H a b c = H b a c) ∧
  ∀ a b c, H a b c = true → A a b = true

@[expose] public def degree (A : V → V → Bool) (a : V) : ℝ :=
  ∑ b, if A a b then 1 else 0

@[expose] public def completions (H : V → V → V → Bool) (a b : V) : ℝ :=
  ∑ z, if H a b z then 1 else 0

/-- All common neighbours minus permitted completions, on an edge. -/
@[expose] public def missing (A : V → V → Bool) (H : V → V → V → Bool) (a b : V) : ℝ :=
  (∑ z, (if A a z && A b z then 1 else 0 : ℝ)) - completions H a b

/-- One nonnegative weight per unordered triangle, zero outside H.
For fixed a,b each third vertex is counted exactly once. -/
@[expose] public def Decomposes (A : V → V → Bool) (H : V → V → V → Bool) : Prop :=
  ∃ w : V → V → V → ℝ,
    (∀ a b z, 0 ≤ w a b z) ∧
    (∀ a b z, H a b z = false → w a b z = 0) ∧
    (∀ a b z, w a b z = w b z a) ∧
    (∀ a b z, w a b z = w b a z) ∧
    ∀ a b, (∑ z, w a b z) = if A a b then 1 else 0

@[expose] public def allTriangles (A : V → V → Bool) (a b z : V) : Bool :=
  A a b && A b z && A z a

public theorem local_criterion (A : V → V → Bool) (H : V → V → V → Bool)
    (ha : Simple A) (hh : Permitted A H)
    (hk : ∀ a b, A a b = true →
      3 * completions H a b ≥ 2 * max (degree A a) (degree A b)) :
    Decomposes A H := by
  sorry

public theorem factor_sharp (r : ℝ) (hr : r < 2/3) (N : ℕ) :
    ∃ q : ℕ, 2 ≤ q ∧ N ≤ 3*q ∧
      ∃ (A : (Fin 3 × Fin q) → (Fin 3 × Fin q) → Bool)
        (H : (Fin 3 × Fin q) → (Fin 3 × Fin q) → (Fin 3 × Fin q) → Bool),
        Simple A ∧ Permitted A H ∧
        (∀ a b, A a b = true →
          r * max (degree A a) (degree A b) ≤ completions H a b) ∧
        ¬ Decomposes A H := by
  sorry

public theorem density_region (A : V → V → Bool) (H : V → V → V → Bool)
    (ha : Simple A) (hh : Permitted A H)
    (d₁ d₂ : ℝ) (_hd₁ : 0 ≤ d₁) (_hd₂ : 0 ≤ d₂) (hregion : 4*d₁ + 3*d₂ ≤ 1)
    (hd : ∀ a, (1-d₁) * Fintype.card V ≤ degree A a)
    (hm : ∀ a b, A a b = true → missing A H a b ≤ d₂ * Fintype.card V) :
    Decomposes A H := by
  sorry

public theorem fractional_nash_williams (A : V → V → Bool) (ha : Simple A)
    (hd : ∀ a, 3 * (Fintype.card V : ℝ) ≤ 4 * degree A a) :
    Decomposes A (allTriangles A) := by
  sorry

public theorem fractional_sts_threshold (ε c : ℝ) (he : 0 ≤ ε) (_he' : ε < 1) :
    (∃ N : ℕ, ∀ (W : Type) [Fintype W], N ≤ Fintype.card W →
      ∀ (A : W → W → Bool) (H : W → W → W → Bool),
      Simple A → Permitted A H →
      (∀ a b, A a b = true → ∃ z, H a b z = true) →
      (∀ a, (1 - ε) * ((Fintype.card W : ℝ) - 1) ≤ degree A a) →
      (∀ a b, A a b = true → c * ((Fintype.card W : ℝ) - 2) ≤ completions H a b) →
      Decomposes A H) ↔ 2 / 3 < c := by
  sorry

public theorem finite_sts_upper {W : Type} [Fintype W]
    (A : W → W → Bool) (H : W → W → W → Bool)
    (ha : Simple A) (hh : Permitted A H)
    (hk : ∀ a b, A a b = true →
      2 * ((Fintype.card W : ℝ) - 1) ≤ 3 * completions H a b) :
    Decomposes A H := by
  sorry

public theorem finite_sts_lower (q s : ℕ) (hq : 1 ≤ q) (hs : s ≤ 2) (_hn : 4 ≤ 3*q+s) :
    ∃ (W : Type) (inst : Fintype W), letI := inst
      Fintype.card W = 3*q+s ∧
      ∃ (A : W → W → Bool) (H : W → W → W → Bool),
        Simple A ∧ Permitted A H ∧ (∀ a b, A a b = true ↔ a ≠ b) ∧
        (∀ a b, A a b = true → 2*(q : ℝ)-2+s ≤ completions H a b) ∧
        ¬ Decomposes A H := by
  sorry

public theorem finite_sts_six :
    ∃ (A : Fin 6 → Fin 6 → Bool) (H : Fin 6 → Fin 6 → Fin 6 → Bool),
      Simple A ∧ Permitted A H ∧ (∀ a b, A a b = true ↔ a ≠ b) ∧
      (∀ a b, A a b = true → 3 ≤ completions H a b) ∧ ¬ Decomposes A H := by
  sorry

end

end LocalTriangles
