module

public import Proofs.lattice_valuation_measure
import Proofs.weighted_cross_integral
import Proofs.joint_step_measure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
def cross_integral (x y : step_function_structure_entropy_decomposition_determinant L) : ℝ := ∫ p, p.1 * p.2 ∂joint_step_measure x y
theorem sq_eq_integral_diff_sq (x y : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint_step_measure x y :=
  step_function_convergence.sq_eq_integral_diff_sq x y
theorem integrable_rel_step (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => valued_lattice.rel (x.step a) (y.step (a - r)) :=
  step_function_convergence.integrable_rel_step x y r
theorem eq_drop (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) (hr : 0 ≤ r) :
    cross_rel x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂joint_step_measure x y :=
  step_function_convergence.eq_drop x y r
theorem integrable_on (x y : step_function_structure_entropy_decomposition_determinant L) : IntegrableOn (cross_rel x y) (Set.Ioi 0) :=
  step_function_convergence.integrable_on x y
theorem sum_in_sublattice {S : Sublattice L} {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (height_sum_le_bounded_arithmetic_instances_3 x y).step c ∈ S :=
  step_convolution_cross_integrals.sum_in_sublattice hx hxS hyS c
theorem lattice_op_symmetric (x y : step_function_structure_entropy_decomposition_determinant L) : height_sum_le_bounded_arithmetic_instances_3 x y = height_sum_le_bounded_arithmetic_instances_3 y x :=
  step_convolution_cross_integrals.lattice_op_symmetric x y
theorem deg_sublattice_subadditivity (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : step_function_structure_entropy_decomposition_determinant L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : degree_integral_orthogonal_pair_lattice_steps deg x + degree_integral_orthogonal_pair_lattice_steps deg y ≤ degree_integral_orthogonal_pair_lattice_steps deg (height_sum_le_bounded_arithmetic_instances_3 x y) :=
  step_convolution_cross_integrals.deg_sublattice_subadditivity deg S h0 sup hx hy hxS hyS
theorem joint_measure_map_under_composition (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (comp φ hφ x) (comp ψ hψ y) = (joint_step_measure x y).map fun p => (φ p.1, ψ p.2) :=
  step_convolution_cross_integrals.joint_measure_map_under_composition φ ψ hφ hψ x y
theorem joint_measure_diagonal (x : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure x x = x.measure_m_equals_opaque_constant.map fun a => (a, a) :=
  step_convolution_cross_integrals.joint_measure_diagonal x
theorem scaled_product_measure (s t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (scaling s x) (scaling t y) = (joint_step_measure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  step_convolution_cross_integrals.scaled_product_measure s t x y
theorem measure_map_sum_coordinates (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure x (height_sum_le_bounded_arithmetic_instances_3 x y) = (joint_step_measure x y).map fun p => (p.1, p.1 + p.2) :=
  step_convolution_cross_integrals.measure_map_sum_coordinates x y
theorem eq_map_sum (x y : step_function_structure_entropy_decomposition_determinant L) : (height_sum_le_bounded_arithmetic_instances_3 x y).measure_m_equals_opaque_constant = (joint_step_measure x y).map fun p => p.1 + p.2 :=
  step_convolution_cross_integrals.eq_map_sum x y
theorem subadditivity_of_distance (z : step_function_structure_entropy_decomposition_determinant L) {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite)
    (hy : (Set.range y.step).Finite) :
    cross_integral z x + cross_integral z y ≤ cross_integral z (height_sum_le_bounded_arithmetic_instances_3 x y) :=
  step_convolution_cross_integrals.step_functional_superadditive z hx hy
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
