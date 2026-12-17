module
public import Proofs.height_bound_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Fintype (card)

theorem combined_implication_4_height_bound_roth_theorem (frame : valuation_and_derivation_properties) (types : variable_rename_invariance) (normalized_weyl_element : polynomial_renaming_construction)
    (h_remaining_25 : germ_vanishing_polynomial) (push : logarithmic_coefficient_bounds) (main_conjunction_of_bounds : parameter_inequality_chain_height_bound_roth_theorem) : singleton_degree_approximation := by
  intro main_height_bound_result_hensel_lift_main_2 h_main_bound h_extra_13 germ_matrix_rank_determinant_number_field_approximation_and_witt_vectors dependent 𝒢 a X L J ι κ β _ _ _ _ f v u ha h_intro_hypothesis_2
    h_snd_eq_zero hbasis h_forall_b_y hind cl_plus_aj_bound
  obtain ⟨hs, h_a_le_l, l_pos, hX, m, h_height_error_eq, h_log_house_bound_25⟩ := h_intro_hypothesis_2
  obtain ⟨h1, h2, h3, h4, h5⟩ := main_conjunction_of_bounds a L m X J ha h_a_le_l hX h_height_error_eq
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))) h_height_error_eq
  have ready : 𝒢.valuation_compatibility_state_machine_expansion a X L 2 :=
    ((((h_extra_13 ℚ 𝒢 a X L).2.2.2.2.2.2 (threshold_power a 9 * L) J ⟨hs, h_a_le_l, l_pos, hX, m, h_height_error_eq, h_log_house_bound_25⟩).2
      a L (threshold_power a 9 * L) hs h_a_le_l l_pos).2.1 2) (by omega)
  obtain ⟨I, P, hI, det_bound_divisibility, h_generic, hP⟩ :=
    frame h_extra_13 germ_matrix_rank_determinant_number_field_approximation_and_witt_vectors dependent 𝒢 a X L ι κ β f v u ready h_snd_eq_zero.1 hbasis h_forall_b_y hind
  have hβ : card β ≤ a := le_trans (Fintype.card_le_of_injective I hI) h_snd_eq_zero.1.1
  obtain ⟨H, h_alg_indep_apply, hns_result, h_weyl⟩ := normalized_weyl_element main_height_bound_result_hensel_lift_main_2 h_main_bound types a X (L + threshold_power a 2)
    (2 * (m + 1) * size (One.threshold_parameter (2 * a + 1) a (L + threshold_power a 2) + threshold_power a 1)) J ι β
    (𝒢.z.val ∘ f) (𝒢.row_at_label u f) I P ha h3 h_snd_eq_zero.1.1 hX left_kernel_of_one_minus_eps (fun l => (h_snd_eq_zero.1.2 l).2)
    h_snd_eq_zero.2 hI det_bound_divisibility hP h4 cl_plus_aj_bound
  obtain ⟨p, hp0, h_push_condition, push_result⟩ := push h_extra_13 h_remaining_25 𝒢 a X L
    (One.threshold_parameter (2 * a + 1) a (L + threshold_power a 2)) (threshold_power a 9 * L) m J β (f ∘ I) H hs hβ h_a_le_l
    (by omega) h1 hX (fun b => (h_snd_eq_zero.1.2 (I b)).1) h_generic h_alg_indep_apply hns_result h_weyl h5
  exact h_log_house_bound_25 p hp0 h_push_condition push_result

end bounded_height_framework_2.V.height_bound_roth_theorem
