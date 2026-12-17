module
public import Proofs.witt_graded_element
public import Proofs.weight_bound_finitely_supported
import Proofs.support_restriction_commutation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open teichmuller_coefficient_annihilator in
theorem existence_of_dependent_prime {c : ℕ → ℕ} (hc : witt_vector_multiplicative_function p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, lifting_structure_graded_ideal_witt_constructions p dep K π (product_expansion_from_integer_weights p dep c K) := by
  choose π hS pred_trace using fun (N : ℝ) (hN : N ≤ p) => existence_approximate_bound (dep := dep) (K := K) hc hN
  have hb : ∀ N hN τ (P : ℝ → Prop),
      (restrictSupport K {a : spanning_communicator_condition dep | P (weighted_finsupp_weight_graded_ideal_witt_constructions p τ a)}).map (π N hN) =
        dual_annihilator_of_submodule p dep K N (restrictSupport K {a : spanning_communicator_condition dep | ¬ P (degree_2 p τ a)}) := fun N hN τ P => by
    simpa only [eq_composition_teichmuller_coefficient_annihilator, weight_equals_digit_sum] using hS N hN fun w => P (weight_value p dep τ w)
  have independent_on_Z : ∀ N hN τ γ, (weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K τ γ).map (π N hN) = dual_annihilator_of_submodule p dep K N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K τ γ) :=
    fun N hN τ γ => by simpa only [weight_ge_submodule_graded_ideal_witt_constructions_3, weight_lt_submodule_graded_ideal_witt_constructions_2, not_le] using hb N hN τ (γ ≤ ·)
  have htop : ∀ N hN, (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep K 1 N).map (π N hN) = ⊤ := fun N hN => by
    rw [← restrict_support_full_is_top]; simpa only [weight_lt_submodule_graded_ideal_witt_constructions_3, weight_ge_submodule_graded_ideal_witt_constructions_2, not_lt] using hb N hN 1 (· < N)
  refine ⟨fun N => if hN : N ≤ p then π N hN else 0, fun N hN => ?_, fun N hN => ?_,
    constant_coeff_of_witt_construction hc.zero, fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;>
    simp only [dif_pos hN]
  · exact LinearMap.range_eq_top.1 (top_unique ((htop N hN).symm.trans_le LinearMap.map_le_range))
  · exact ker_eq_submodule_given_map_conditions _ (htop N hN) ((independent_on_Z N hN 1 N).trans restrict_support_empty_is_bot)
  · exact pred_trace N hN z _ _ (by simpa only [weight_le_submodule_graded_ideal_witt_constructions_3, weight_gt_submodule, not_le] using hb N hN _ (· ≤ θ))
  · exact independent_on_Z N hN τ γ

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
