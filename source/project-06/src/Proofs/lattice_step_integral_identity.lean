module

public import Proofs.lattice_val_measure
import Proofs.cross_integral_properties
import Proofs.shifted_lattice_integrability

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
def cross_integral (x y : step_function_structure_entropy_decomposition_determinant L) : ℝ := ∫ p, p.1 * p.2 ∂joint_step_measure x y
theorem squared_distance_integral_identity (x y : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint_step_measure x y := step_function_convergence.squared_distance_integral_identity x y
theorem rel_of_step_functions_integrable (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => valued_lattice.rel (x.step a) (y.step (a - r)) := step_function_convergence.rel_of_step_functions_integrable x y r
theorem dist_eq_drop (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) (hr : 0 ≤ r) : cross_rel x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂joint_step_measure x y :=
  step_function_convergence.dist_eq_drop x y r
theorem integrable_on_positive_reals_of_pair_function (x y : step_function_structure_entropy_decomposition_determinant L) : IntegrableOn (cross_rel x y) (Set.Ioi 0) := step_function_convergence.integrable_on_positive_reals_of_pair_function x y
theorem step_in_sublattice {S : Sublattice L} {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (eval_finset_sum_valuation_height_bounds_5 x y).step c ∈ S := step_convolution_cross_integrals.step_in_sublattice hx hxS hyS c
theorem convolution_step_commutative (x y : step_function_structure_entropy_decomposition_determinant L) : eval_finset_sum_valuation_height_bounds_5 x y = eval_finset_sum_valuation_height_bounds_5 y x := step_convolution_cross_integrals.convolution_step_commutative x y
theorem degree_subadditivity_sum (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : step_function_structure_entropy_decomposition_determinant L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : degree_integral_orthogonal_pair_lattice_steps deg x + degree_integral_orthogonal_pair_lattice_steps deg y ≤ degree_integral_orthogonal_pair_lattice_steps deg (eval_finset_sum_valuation_height_bounds_5 x y) :=
  step_convolution_cross_integrals.degree_subadditivity_sum deg S h0 sup hx hy hxS hyS
theorem pair_map_composition (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (comp φ hφ x) (comp ψ hψ y) = (joint_step_measure x y).map fun p => (φ p.1, ψ p.2) := step_convolution_cross_integrals.pair_map_composition φ ψ hφ hψ x y
theorem pair_diagonal (x : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure x x = x.C_measure_equals.map fun a => (a, a) := step_convolution_cross_integrals.pair_diagonal x
theorem scaled_product_measure (s t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (loc_scale s x) (loc_scale t y) = (joint_step_measure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  step_convolution_cross_integrals.scaled_product_measure s t x y
theorem map_sum_coordinates (x y : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure x (eval_finset_sum_valuation_height_bounds_5 x y) = (joint_step_measure x y).map fun p => (p.1, p.1 + p.2) := step_convolution_cross_integrals.map_sum_coordinates x y
theorem eq_map_sum (x y : step_function_structure_entropy_decomposition_determinant L) : (eval_finset_sum_valuation_height_bounds_5 x y).C_measure_equals = (joint_step_measure x y).map fun p => p.1 + p.2 := step_convolution_cross_integrals.eq_map_sum x y
theorem subadditivity_of_weighted_sum (z : step_function_structure_entropy_decomposition_determinant L) {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    cross_integral z x + cross_integral z y ≤ cross_integral z (eval_finset_sum_valuation_height_bounds_5 x y) := step_convolution_cross_integrals.cross_integral_subadditive z hx hy
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
