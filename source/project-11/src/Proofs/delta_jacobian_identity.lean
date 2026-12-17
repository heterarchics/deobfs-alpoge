module

public import Proofs.jacobian_normalization_convergence
import Proofs.antitone_transform_bound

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

theorem J_integral_formula {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ)) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product)
    (hx' : x'.is_admissible_path_admissible_path_inner_product) (ϑ : ℝ) : Z.Δ ℓ (zeta_function_structure.shifted_pair x x' ϑ) = Z.J (zeta_function_structure.shifted_pair x x' ϑ) := by
  rcases le_total 0 ϑ with h_threshold_pos | h_threshold_pos
  · exact symmetric_excess_distance.delta_eq_j_on_flow Z hℓ R hx hx' h_threshold_pos
  · rw [symmetric_excess_distance.function_symmetry_intermediate (Z.model.limit_of_primewise_limit.f_is_additive ℓ hℓ) hx hx', symmetric_excess_distance.function_symmetry_intermediate Z.model.f_is_additive hx hx',
      symmetric_excess_distance.delta_eq_j_on_flow Z hℓ R hx' hx (neg_nonneg.2 h_threshold_pos)]
theorem delta_satisfies_condition_modular_action_jacobian_2 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ)) : additive_on_segments path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc => (Z.J_integral_formula hℓ R hx hx' ϑ).trans (Z.model.pair I x x' ϑ hx hx' hc)
theorem matrix_transform_step_identity {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → path_x pair_index_type_entropy_decomposition_determinant) (b : κ → ℝ) (hx : ∀ i, (x i).is_admissible_path_admissible_path_inner_product) :
    R.T.rank_in_subset (R.T.saturation_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.upper_set (x i) (b i))) =
      finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (Z.F (x i)).step (b i)) := by
  simpa only [symmetric_excess_distance.continuous_composed_function, symmetric_excess_distance.discrete_step_function, zero_add, matrix_sub_unit_commutes] using symmetric_excess_distance.continuous_and_discrete_agree_at_zero Z hℓ R (Z.delta_satisfies_condition_modular_action_jacobian_2 hℓ R) v hx b

end normalization_structure

end entropy_decomposition_determinant
