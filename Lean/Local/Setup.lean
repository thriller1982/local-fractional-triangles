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

end

end LocalTriangles
