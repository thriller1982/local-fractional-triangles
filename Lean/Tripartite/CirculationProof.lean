module

import Mathlib.Tactic
public import Tripartite.Duality

open scoped BigOperators Topology
open Filter

namespace FractionalTripartite

noncomputable section
open Classical

namespace DirectedTriangles

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

/-- The quantitative hypothesis is the one needed by the circulation argument:
every edge has at least two thirds of each endpoint's degree many completions. -/
public theorem circulation_decomposition
    (balanced : G.Circulation (fun _ => 1))
    (degTail : ∀ e, 2 * G.tailSum (fun _ => 1) (G.tail e) ≤ 3 * (Nat.card (G.Occ e) : ℝ))
    (degHead : ∀ e, 2 * G.tailSum (fun _ => 1) (G.head e) ≤ 3 * (Nat.card (G.Occ e) : ℝ)) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ e, G.edgeLoad w e = 1 := by
  apply G.decomposition_of_dual
  intro c htri
  obtain ⟨x,hx,hcirc,hmax⟩ := G.potential_max c
  let d := G.tailSum x
  let D := G.tailSum (fun _ => 1)
  let w := G.triangleWeight x d
  let L := G.edgeLoad w
  let K := G.vertexLoad w
  let r : E → ℝ := fun e => 2-L e
  have hw (t : T) : 0 ≤ w t := G.triangleWeight_nonneg hx (G.tailSum_nonneg hx) t
  have hr1 (v : V) : G.tailSum r v = 2*D v-K v := by
    simp only [r, G.tail_sub, L, G.tail_edgeLoad]
    congr 1
    simp only [D, tailSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split <;> norm_num
  have hr2 (v : V) : G.headSum r v = 2*D v-K v := by
    simp only [r, G.head_sub, L, G.head_edgeLoad]
    congr 1
    rw [show D v = G.headSum (fun _ => 1) v from balanced v]
    simp only [headSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split <;> norm_num
  have hr0 (e : E) (he : x e = 0) : 0 ≤ r e := by
    exact sub_nonneg.mpr (G.zero_edge_bound hx hcirc e he)
  have hf := G.potential_derivative c x r
  have hopt := derivative_nonpos_of_eventually hf (by
    filter_upwards [eventually_nonneg_step hx hr0] with s hs
    simp only [zero_mul, add_zero]
    apply hmax _ hs
    intro v
    rw [G.tail_add_smul, G.head_add_smul, hcirc v, hr1 v, hr2 v])
  have hlin : 2*(∑ e, c e) ≤ ∑ e, c e * r e := by
    have hh := Finset.sum_nonpos fun t (_ : t ∈ Finset.univ) =>
      mul_nonpos_of_nonneg_of_nonpos (hw t) (htri t)
    simp only [r, mul_sub, Finset.sum_sub_distrib, L, G.finish_edgeLoad]
    simp_rw [mul_comm (c _) 2, ← Finset.mul_sum]
    linarith
  have hcount (e : E) : G.edgeLoad (fun _ => 1) e = (Nat.card (G.Occ e) : ℝ) := by
    rw [G.edgeLoad_occ, Nat.card_eq_fintype_card]
    simp
  have hpenalty : (∑ v, d v^3 * (2*D v)) ≤ ∑ v, d v^3 * K v := by
    rw [show (∑ v, d v^3 * K v) = ∑ t, G.triangleCost x d t by
      change (∑ v, _ * G.vertexLoad w v) = _
      rw [G.finish_vertexLoad]
      exact Finset.sum_congr rfl (fun t _ => G.cost_cancel hx t)]
    have hswap : (∑ t, G.triangleCost x d t) =
        ∑ e, (3/2 : ℝ)*G.edgeLoad (fun _ => 1) e * G.arcCost x d e := by
      unfold triangleCost
      calc
        _ = (3/2 : ℝ)*(∑ t, ∑ i, G.arcCost x d (G.edge t i)) := by rw [Finset.mul_sum]
        _ = (3/2 : ℝ)*(∑ e, G.arcCost x d e * G.edgeLoad (fun _ => 1) e) := by
          rw [G.finish_edgeLoad]
          simp
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          ring
    rw [hswap]
    have hst : (∑ v, d v^3 * (2*D v)) =
        ∑ e, x e * (D (G.tail e) * d (G.tail e)^2 + D (G.head e) * d (G.head e)^2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← G.sum_tail x (fun v => D v*d v^2), ← G.sum_head x (fun v => D v*d v^2),
          ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [← hcirc v]
      change d v^3*(2*D v) = d v*(D v*d v^2)+d v*(D v*d v^2)
      ring
    rw [hst]
    apply Finset.sum_le_sum
    intro e _
    have h₁ : D (G.tail e) ≤ (3/2 : ℝ)*G.edgeLoad (fun _ => 1) e := by
      rw [hcount]
      linarith [degTail e]
    have h₂ : D (G.head e) ≤ (3/2 : ℝ)*G.edgeLoad (fun _ => 1) e := by
      rw [hcount]
      linarith [degHead e]
    unfold arcCost
    calc
      _ ≤ x e * ((3/2 : ℝ)*G.edgeLoad (fun _ => 1) e*d (G.tail e)^2 +
                  (3/2 : ℝ)*G.edgeLoad (fun _ => 1) e*d (G.head e)^2) := by
        gcongr
        exact hx e
      _ = _ := by ring
  have hpr : (∑ v, d v^3 * G.tailSum r v) ≤ 0 := by
    simp only [hr1, mul_sub, Finset.sum_sub_distrib]
    linarith
  change (∑ e, c e*r e) - (∑ v, d v^3*G.tailSum r v) ≤ 0 at hopt
  linarith

end DirectedTriangles

end

end FractionalTripartite
