import Proofs.group_action_lie_algebra_2
import Proofs.multivariate_univariate_approximation
import Proofs.galois_coercion_approximation
import Proofs.symmetric_matrix_eps_shift
import Proofs.torus_period_domain_axioms

set_option autoImplicit false
namespace automorphic_forms.main_hypothesis_bundle_derivation_property_equivalence
open matrix_quadratic_form_bounds axiom_bundle_derivations

theorem of_lb_and : Top.symplectic_structure := by
  refine ⟨axiom_bundle_derives_period_domain_axiom ⟨⟩, derive_symplectic_action_axiom ⟨⟩, prop_6_2 ⟨⟩, prop_13_axiom_bundle_derivations ⟨⟩, prop_14_axiom_bundle_derivations ⟨⟩, analytic_closure_implies_arithmetic_group_properties ⟨⟩, compact_finiteness_and_closure_holds ⟨⟩, prop_8 ⟨⟩, minimal_set_characterization_from_axioms ⟨⟩,
    height_submodule_existence_from_axioms ⟨⟩, prop_F_holds_axiom_bundle_derivations_10 ⟨⟩, prop_F_holds_axiom_bundle_derivations_11 ⟨⟩, fun g => ?_⟩
  obtain ⟨c, hc, h_main_bound_2⟩ := axiom_bundle_derives_torus_shift_covering ⟨⟩ g
  obtain ⟨M₀, h₀, h⟩ := ((((axiom_bundle_derives_forall_g_exists_base ⟨⟩ g).tower_le_prod (derive_field_automorphism_compatibility ⟨⟩ g)).tower_le_prod (prop_2_2 ⟨⟩ g)).tower_le_prod (prop_4_2 ⟨⟩ g c hc)).tower_le_prod
    (prop_l_from_object ⟨⟩ g)
  refine ⟨M₀, h₀, fun M m1 double_poly_map => ?_⟩
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, c', k, hk⟩ := h M m1 double_poly_map
  have hs := index_finset_sigma_from_axioms ⟨⟩ g _ 𝒯 l ga
  have hm := prop_12_adjoin_divisibility_from_axioms ⟨⟩ g _ 𝒯 l
  refine ⟨𝒯, l, (field_prop_4_dimension_equals_height_from_axioms ⟨⟩ _ _ _ _ _ hm).1, (prop_F_holds_axiom_bundle_derivations_4 ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs).1,
    prop_F_holds_axiom_bundle_derivations_9 ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs ⟨c', k, fun d p hp hd => ?_⟩ (prop_holds_axiom_bundle_derivations_2 ⟨⟩ g _ 𝒯 c l as hc h_main_bound_2 co)⟩
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
  exact ⟨n, h4, (((minimal_set_characterization_from_axioms ⟨⟩ g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

theorem invertible_diagonalization : galois_coercion_approximation := galois_coercion_approximation.invertible_diagonalization (axiom_bundle_derives_torus_shift_covering ⟨⟩) (axiom_finite_centers_finite_from_axioms ⟨⟩) (derive_symplectic_action_axiom ⟨⟩) (prop_5_2 ⟨⟩) (prop_7_2 ⟨⟩) (prop_13_axiom_bundle_derivations ⟨⟩) (prop_14_axiom_bundle_derivations ⟨⟩)

theorem derived_instance_from_transcendence_and_automorphic_hypotheses (matrix_int_to_zmod : is_regular_zero) (construct_lattice_data : automorphic_form_factorization) (symplectic_period_domain_finite_index_correspondence : matrix_trace_polynomial_growth) (p_adic_norm_formula : m_def_14) : field_galois_approximation :=
  Top.main_theorem_27 of_lb_and invertible_diagonalization symplectic_period_domain_finite_index_correspondence p_adic_norm_formula (prop_canonical_bound.tendsto_pow_zero_of_eps of_lb_and.l1 of_lb_and.lie_algebra_decomp (main_implication_statement_from_axioms ⟨⟩) matrix_int_to_zmod construct_lattice_data symplectic_period_domain_finite_index_correspondence p_adic_norm_formula) (weight_inclusion.affine_set of_lb_and.l1) (lift_property_through_extension.multivariate_to_univariate_approximation_instance_multivariate_univariate_approximation of_lb_and.n1)

end automorphic_forms.main_hypothesis_bundle_derivation_property_equivalence
