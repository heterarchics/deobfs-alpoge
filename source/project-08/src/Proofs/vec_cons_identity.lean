module
public import Proofs.galois_modular_hypotheses
public import Proofs.modular_form_cusp
public import Proofs.cyclotomic_galois_realization
public import Proofs.valuation_bounds_number_field
public import Proofs.sl2_modular_norm_bound
public import Proofs.root_of_unity_conjugation
public import Proofs.theta_series_gaussian_bounds
public import Proofs.modular_form_norm_bounds_2
public import Proofs.qparam_series_cusp
public import Proofs.alg_closed_field_iso
public import Proofs.weil_tensor_modular_form

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
open scoped MatrixGroups

private lemma vec_cons_one_mul_eq_id {p : ℕ} (a : Fin 2 → ZMod p) : ![a 0, 1 * a 1] = a := by
  ext i
  fin_cases i <;> simp

theorem main_theorem_conjunction_holds_valuation_height_bounds_5 : conjunction_galois_modular_hypotheses := by
  intro alt_path_symplectic h_deriv_integrable twisted_period_equiv h_one_le_max F _ _ W p n s k _ κ ρ ι τ μ e f ζ H x hΔ hp hT hS hW infimum_related_value he hf hζ hσ hH
    hx
  classical
  have h_size_param : nonvanishing_implies_target :=
    modular_form_cusp_main_result cyclotomic_galois_realization_main modular_form_implication_chain_instance valuation_to_archimedean_implication_instance
      archimedean_bound_implication_modular_forms_eisenstein_galois_2 integer_modular_forms_existence algebraic_closure_embedding_property_instance representation_norm_bound_holds
      eta_and_kappa_norm_bounds_hold modular_form_discriminant_or_e4_lower_bound
  have hprim : IsPrimitiveRoot ζ p := sl2_stabilizer_weil.std_add_char_is_primitive_root_sl2_stabilizer_weil ι ζ hζ
  refine h_size_param alt_path_symplectic h_deriv_integrable twisted_period_equiv h_one_le_max F W p n s k κ ρ H ι τ μ f ζ hΔ hp hT hS hW infimum_related_value hf hζ ?_ ?_
  · intro σ h_sigma_fixes_zeta
    obtain ⟨t, g, ht, hact, complex_sign_to_zmod2⟩ := hσ σ
    obtain rfl : t = 1 := sl2_stabilizer_weil.primitive_root_power_eq_one_implies_one hprim (by rw [← ht, h_sigma_fixes_zeta])
    refine ⟨g, hH σ g fun a => ?_, complex_sign_to_zmod2⟩
    rw [hact a, vec_cons_one_mul_eq_id]
  · intro h0
    apply hx
    have h1 : orbit_sum_over_subgroup ρ H (theta_series_mod_p κ τ) =
        sum_over_group_elements ρ (Finset.univ.filter (· ∈ H)) (theta_series_mod_p κ τ) := rfl
    rw [h1, h0]
    rfl

end valuation_height_bounds_4
