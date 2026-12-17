module
public import Proofs.valuation_subring_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open diophantine_approximation_height_bounds

theorem main_implication_seven_hypotheses (h_lv_zero : simplified_height_bound) (h_symplectic_invariance : property_v_rational_descent)
    (h_theta_transform : property_v_derivations_basis_kahler_differential_scheme_theory_2) (h_eval_eq_12 : property_v_evaluation_determinant) (hLog : property_v_pair_membership)
    (is_open_n : property_v_main_implication) (h_intro_23 : fg_subalgebra_empty_hom_implies_property) : property_v_subring_extension := by
  intro k _ _ V n hn Y hY F _ _ _
  obtain ⟨A, hA, hE⟩ := is_open_n h_lv_zero h_symplectic_invariance h_theta_transform h_eval_eq_12 hLog k V.function_field_adjoin n Y hn hY F
  exact h_intro_23 k V F A hA hE

theorem main_result_six_hypotheses_kahler_differential_scheme_theory (h_valuation_norm : regular_local_rings_implies_integrally_closed) (kahler_diff_hypothesis : integrally_closed_implies_height_one_valuation_kahler_differential_scheme_theory_2)
    (hDiv : height_one_prime_is_valuation_subring) (h_extra_29 : differential_form_spanning_localization_kahler_differential_scheme_theory_2) (universal_condition : differential_form_universal_condition)
    (field_ext_intro : combined_implication_differential_forms) : differential_form_valuation_to_prime_transfer :=
  field_ext_intro (kahler_diff_hypothesis h_valuation_norm) hDiv h_extra_29 universal_condition

theorem condition_monotone_in_set {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {S T : Set K}
    (hST : S ⊆ T) {ω : tensor_exterior_power k K n m} (hω : is_expressible_over_set k n m S ω) :
    is_expressible_over_set k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => hST (hc a), fun a e i => hST (hz a e i), rfl⟩

theorem auxiliary_result_five_hypotheses (h_prop_4 : property_v_finite_subalgebra_cover) (hMod : nonempty_kahler_differential_scheme_theory_2)
    (h_module_ext : valuation_subring_covering_finitely_generated) (field_ext_intro : differential_form_valuation_to_prime_transfer) (h_main_implication_4 : property_v_subring_extension) :
    property_v_valuation_ring_extension := by
  intro k _ _ V n hn subordinate_pair_2 F _ _ _
  obtain ⟨hT, m, ω, h_ae_linear, hω⟩ := subordinate_pair_2
  obtain ⟨J, A, hA, hcov⟩ := h_prop_4 k V.function_field_adjoin n hT (hMod k V)
  obtain ⟨Y, hY⟩ := h_module_ext k V.function_field_adjoin (hMod k V) J A (fun j => (hA j).1) hcov
  refine h_main_implication_4 k V n hn Y ⟨hT, m, ω, h_ae_linear, fun i b q => ?_⟩ F
  obtain ⟨j, p, hp⟩ := hY b q
  exact condition_monotone_in_set hp (field_ext_intro k _ n m (A j) (hA j) hT (ω i) (hω i) p)

theorem modular_result_three_hypotheses (hMod : nonempty_kahler_differential_scheme_theory_2) (auxiliary_inequality_main_result : differential_form_localization_property)
    (h_main_implication_4 : property_v_subring_extension) : property_v_valuation_subring_cover_extension := by
  intro k _ _ V n hn subordinate_pair_2 F _ _ _
  obtain ⟨hT, m, ω, h_ae_linear, hω⟩ := subordinate_pair_2
  obtain ⟨Y, hY⟩ := auxiliary_inequality_main_result k V.function_field_adjoin n m (n + 1) ω (hMod k V) hω
  exact h_main_implication_4 k V n hn Y ⟨hT, m, ω, h_ae_linear, hY⟩ F

theorem combined_result_fifteen_hypotheses (h_lv_zero : simplified_height_bound) (h_prop_4 : property_v_finite_subalgebra_cover)
    (h_symplectic_invariance : property_v_rational_descent) (h_theta_transform : property_v_derivations_basis_kahler_differential_scheme_theory_2) (h_eval_eq_12 : property_v_evaluation_determinant)
    (hLog : property_v_pair_membership) (is_open_n : property_v_main_implication) (h_intro_23 : fg_subalgebra_empty_hom_implies_property)
    (hMod : nonempty_kahler_differential_scheme_theory_2) (h_module_ext : valuation_subring_covering_finitely_generated) (h_valuation_norm : regular_local_rings_implies_integrally_closed)
    (kahler_diff_hypothesis : integrally_closed_implies_height_one_valuation_kahler_differential_scheme_theory_2) (hDiv : height_one_prime_is_valuation_subring) (h_extra_29 : differential_form_spanning_localization_kahler_differential_scheme_theory_2)
    (universal_condition : differential_form_universal_condition) (field_ext_intro : combined_implication_differential_forms) : property_v_valuation_ring_extension :=
  auxiliary_result_five_hypotheses h_prop_4 hMod h_module_ext
    (main_result_six_hypotheses_kahler_differential_scheme_theory h_valuation_norm kahler_diff_hypothesis hDiv h_extra_29 universal_condition field_ext_intro)
    (main_implication_seven_hypotheses h_lv_zero h_symplectic_invariance h_theta_transform h_eval_eq_12 hLog is_open_n h_intro_23)

end bounded_height_framework.V.extended_scheme_height_properties
