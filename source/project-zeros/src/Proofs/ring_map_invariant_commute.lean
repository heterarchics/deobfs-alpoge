module

public import Proofs.weighted_local_contributions

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem resultant_commutes_with_ring_map_gl2_transform_polynomials (f g : k[X]) : max_nat_degree (f.map φ) (g.map φ) = max_nat_degree f g := by
  simp [max_nat_degree]
theorem one_point_map_commutes (l : OnePoint k) (f g : k[X]) :
    linear_combination_at_point (l.map φ) (f.map φ) (g.map φ) = (linear_combination_at_point l f g).map φ := by
  induction l using OnePoint.rec <;> simp [linear_combination_at_point]
theorem one_point_invariant_under_map (b : OnePoint k) (D : ℕ) (q : k[X]) :
    boundary_weight_probabilistic_independence_bounds (b.map φ) D (q.map φ) = boundary_weight_probabilistic_independence_bounds b D q := by
  induction b using OnePoint.rec <;> simp [boundary_weight_probabilistic_independence_bounds, ← eq_rootMultiplicity_map φ.injective]
theorem multi_point_invariant_commutes_with_ring_map (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    local_contribution a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = local_contribution a b l f g := by
  unfold local_contribution
  rw [one_point_map_commutes, resultant_commutes_with_ring_map_gl2_transform_polynomials, one_point_invariant_under_map]
  split_ifs <;> simp_all
theorem binary_op_commutes_with_ring_map (x y : k) : slope_to_one_point (φ x) (φ y) = (slope_to_one_point x y).map φ := by
  by_cases x = 0 <;> simp_all [slope_to_one_point]
theorem ternary_invariant_commutes_with_ring_map (f g : k[X]) (s : OnePoint k) :
    reduce_modulo_place (f.map φ) (g.map φ) (s.map φ) = (reduce_modulo_place f g s).map φ := by
  induction s using OnePoint.rec <;> simp [reduce_modulo_place, resultant_commutes_with_ring_map_gl2_transform_polynomials, ← binary_op_commutes_with_ring_map]
end entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials
