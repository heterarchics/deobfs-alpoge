module

public import Proofs.local_deficiency_weighted

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem resultant_map_commutes_gl2_transform_polynomials (f g : k[X]) : max_nat_degree (f.map φ) (g.map φ) = max_nat_degree f g := by
  simp [max_nat_degree]

theorem one_point_resultant_map (l : OnePoint k) (f g : k[X]) : linear_combination_at_point (l.map φ) (f.map φ) (g.map φ) = (linear_combination_at_point l f g).map φ := by
  cases l <;> simp [linear_combination_at_point]

theorem evaluation_map_commutes (b : OnePoint k) (D : ℕ) (q : k[X]) : local_deficiency (b.map φ) D (q.map φ) = local_deficiency b D q := by
  cases b
  · simp [local_deficiency]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem generalized_resultant_map (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    local_contribution a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = local_contribution a b l f g := by
  by_cases h₀ : linear_combination_at_point l f g = 0 <;> simp [local_contribution, resultant_map_commutes_gl2_transform_polynomials, one_point_resultant_map, evaluation_map_commutes, h₀]

theorem pairing_map_commutes_gl2_transform_polynomials (x y : k) : slope_to_one_point (φ x) (φ y) = (slope_to_one_point x y).map φ := by
  by_cases hx : x = 0 <;> simp [slope_to_one_point, hx]

theorem slope_map_commutes (f g : k[X]) (s : OnePoint k) :
    reduce_modulo_place (f.map φ) (g.map φ) (s.map φ) = (reduce_modulo_place f g s).map φ := by
  cases s <;> simp [reduce_modulo_place, resultant_map_commutes_gl2_transform_polynomials, pairing_map_commutes_gl2_transform_polynomials]

end entropy_decomposition_determinant.probabilistic_independence_bounds.gl2_transform_polynomials
