module
public import Proofs.jacobian_normalization_convergence
import Proofs.symmetric_excess_distance

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace normalization_structure
variable (Z : normalization_structure)

theorem delta_equals_jacobian {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ)) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product)
    (hx' : x'.is_admissible_path_admissible_path_inner_product) (ϑ : ℝ) : Z.Δ ℓ (zeta_measure_structure.shifted_pair x x' ϑ) = Z.J (zeta_measure_structure.shifted_pair x x' ϑ) := by
  rcases le_total 0 ϑ with h | h
  · exact symmetric_excess_distance.delta_eq_j_nonneg_shift Z hℓ R hx hx' h
  rw [symmetric_excess_distance.interpolation_functional_equation (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive hx hx',
    symmetric_excess_distance.interpolation_functional_equation Z.model.derivative_region.f_prime_additive hx hx',
    symmetric_excess_distance.delta_eq_j_nonneg_shift Z hℓ R hx' hx (neg_nonneg.2 h)]
theorem delta_satisfies_condition_modular_action_jacobian_3 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ)) : additive_on_segments path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ) := by
  intro I x x' ϑ hx hx' hc
  refine (Z.delta_equals_jacobian hℓ R hx hx' ϑ).trans ?_
  rw [symmetric_excess_distance.j_kernel_shift_formula Z hx hx', Z.rep.dist_via_support is_entropy_decomposition_determinant_3 Z.model hx hx' hc]
theorem matrix_transform_identity {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → path_x pair_index_type_entropy_decomposition_determinant) (b : κ → ℝ) (hx : ∀ i, (x i).is_admissible_path_admissible_path_inner_product) :
    R.T.rank_in_subset (R.T.base_sum_embedding (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.upper_set (x i) (b i))) =
      finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (Z.F (x i)).step (b i)) := by
  have h := symmetric_excess_distance.continuous_equals_step_composite_at_zero Z hℓ R (Z.delta_satisfies_condition_modular_action_jacobian_3 hℓ R) v hx b
  simp only [symmetric_excess_distance.continuous_composed_function, symmetric_excess_distance.discrete_step_function, zero_add] at h
  rwa [weighted_sup_submodule_matrix_identity]

end normalization_structure

end entropy_decomposition_determinant
