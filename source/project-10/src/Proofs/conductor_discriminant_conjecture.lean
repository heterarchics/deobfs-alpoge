module
public import Proofs.cusp_form_level_restriction
public import Proofs.gamma0_level_raising
public import Proofs.cusp_form_q_expansion
public import Proofs.cusp_form_qexp_convergence
public import Proofs.cusp_form_restriction
public import Proofs.cusp_form_fourier_shift
public import Proofs.upper_triangular_qexp
public import Proofs.unipotent_conjugation
public import Proofs.gauss_sum_cusp_evaluation
public import Proofs.hecke_operator_cusp_form
public import Proofs.modular_q_expansion
public import Proofs.modular_form_eisenstein
public import Proofs.eisenstein_series_lattice
public import Proofs.eisenstein_triple_transform
public import Proofs.cusp_form_conductor_bound
public import Proofs.cusp_form_newform_level
public import Proofs.level_lowering_cusp_form

@[expose] public section

namespace valuation_height_bounds_4

theorem conductor_divides_discriminant_bound_valuation_height_bounds_5_3 (h_bound_25 : hasse_bound_local) (gamma_conj_mod : gamma0_conjugation_mod_pk)
    (h_applied_lemma : fourier_coefficient_divisibility) (h_eisenstein_bounds : eisenstein_series_bounds) : conductor_divides_discriminant_bound_valuation_height_bounds_5_2 :=
  have h_bounded := hecke_property_main_theorem eigenform_implies_newform_level_holds main_result_3 gamma_conj_mod
  have h_intro_21 := main_theorem_multiplicative_eigenvalue_implication eigenform_implies_newform_level_holds main_result_3
  have hType := implies_q_expansion_vanishing_valuation_height_bounds_5_3 residue_class_series_is_cusp_form_holds
  have term_hfzgbc := modular_forms_main_implication_theorem main_result_q_series_coefficient_uniqueness hecke_eigenvalue_congruence_valuation_height_bounds_5_3
    gauss_sum_cusp_form_evaluation_formula hType
  main_result h_bound_25 h_bounded h_intro_21 residue_class_series_is_cusp_form_holds
    (main_chain_to_weierstrass_scalar_applied hType term_hfzgbc h_bounded h_intro_21 h_applied_lemma eigenform_implies_newform_level_holds
      main_result_3)
    (implies_cusp_form_divisor_constraint_valuation_height_bounds_5_3 (eisenstein_stabilizer_polynomial_relation_main h_eisenstein_bounds) q_series_expansion_existence_valuation_height_bounds_5_3)

theorem main_conjecture_implication_full (h_bound_25 : hasse_bound_local) (gamma_conj_mod : gamma0_conjugation_mod_pk)
    (h_applied_lemma : fourier_coefficient_divisibility) (h_eisenstein_bounds : eisenstein_series_bounds) (h_intro_22 : existence_of_period_pair_valuation_height_bounds_5_2)
    (delta_mul_integral : lfunction_is_hasse) (h_intro_6 : conductor_divides_level_valuation_height_bounds_5_3) (h_discriminant_bound : height_lower_bound_c4_c6)
    (h_field_ext_val : main_implies_subconvexity_valuation_height_bounds_5_3) (h_mod_condition : main_consequence_bundle) : main_conjecture_implication_valuation_height_bounds_5 := fun coprime_implies_result hMod =>
  prop_chain_b_main_result h_intro_22 delta_mul_integral nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_3 h_intro_6
    (conductor_divides_discriminant_bound_valuation_height_bounds_5_3 h_bound_25 gamma_conj_mod h_applied_lemma h_eisenstein_bounds) h_discriminant_bound (h_mod_condition coprime_implies_result).2.2.2
    (h_field_ext_val coprime_implies_result) (h_mod_condition coprime_implies_result).1 hMod

end valuation_height_bounds_4
