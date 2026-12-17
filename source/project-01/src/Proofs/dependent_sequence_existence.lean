module
public import Proofs.witt_vector_products
public import Proofs.finsupp_weight_bounds
import Proofs.divided_diff_valuation_map

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open teichmuller_coefficient_annihilator in
theorem existence_dependent_sequence {c : ℕ → ℕ} (hc : additive_polynomial_condition p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, lifting_structure_graded_ideal_witt_constructions p dep K π (product_expansion_from_integer_weights p dep c K) := by
  classical
  choose π₀ map_commutes_homogeneous_component_linear_forms_and_integrality_conditions pred_trace using fun (N : ℝ) (hN : N ≤ p) => bracketing_existence_bound (dep := dep) (K := K) hc hN
  have independent_on_Z : ∀ N hN τ γ, (weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K τ γ).map (π₀ N hN) = dual_annihilator_of_submodule p dep K N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K τ γ) := fun N hN τ γ => by
    simpa only [weight_ge_submodule_graded_ideal_witt_constructions_3, weight_lt_submodule_graded_ideal_witt_constructions_2, weight_via_digit_sequence, weight_equals_digit_sum, not_le] using map_commutes_homogeneous_component_linear_forms_and_integrality_conditions N hN fun w => γ ≤ weight_value p dep τ w
  have hle : ∀ N hN τ γ, (weight_le_submodule_graded_ideal_witt_constructions_3 p dep K τ γ).map (π₀ N hN) = dual_annihilator_of_submodule p dep K N (weight_gt_submodule p dep K τ γ) := fun N hN τ γ => by
    simpa only [weight_le_submodule_graded_ideal_witt_constructions_3, weight_gt_submodule, weight_via_digit_sequence, weight_equals_digit_sum, not_le] using map_commutes_homogeneous_component_linear_forms_and_integrality_conditions N hN fun w => weight_value p dep τ w ≤ γ
  have hlt : ∀ N hN, (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← annihilator_of_small_support_is_top]
    simpa only [weight_lt_submodule_graded_ideal_witt_constructions_3, weight_ge_submodule_graded_ideal_witt_constructions_2, weight_via_digit_sequence, weight_equals_digit_sum, not_lt] using map_commutes_homogeneous_component_linear_forms_and_integrality_conditions N hN fun w => weight_value p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, constant_coeff_generic_eq_one hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact kernel_of_weight_map _ (hlt N hN) ((independent_on_Z N hN 1 N).trans annihilator_of_large_support_is_bot)
  · exact pred_trace N hN z _ _ (hle N hN _ θ)
  · exact independent_on_Z N hN τ γ

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
