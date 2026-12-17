import Proofs.fiber_degree_bound_chain_2
import Proofs.teichmuller_frobenius_witt
import Proofs.three_point_bound
import Proofs.teichmuller_switch_witt_matrix

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.frobenius_teichmuller_torsion_free

variable {p : ℕ} [Fact p.Prime]

theorem hom_monotone {M M' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Λ : matrix_step_filtration_foundations.chain_threshold_structure (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : finite_strict_complete_distance.preserves_length φ)
    (c : matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2 Λ M) : (c.hom φ (hφ Unit)).martingale_total_integral ≤ c.martingale_total_integral :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.hom, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
    exact matrix_step_filtration_foundations.type_c.hom_decreases_rank _ _ _

theorem frobenius_iterated_teichmuller_frobenius_teichmuller_torsion_free_2 (k : ℕ) (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) = WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul, ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem frobenius_iterated_teichmuller_frobenius_teichmuller_torsion_free_3 (k : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (inverse_iterate_frobenius k t)) = WittVector.teichmuller p t := by
  rw [frobenius_iterated_teichmuller_frobenius_teichmuller_torsion_free_2, inverse_iterate_frobenius, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem separation_under (lim : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {x y : M.F} (h : cauchy_seq_witt_vector p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using witt_congruence_pair.Le_refl x le_rfl⟩ h

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.frobenius_teichmuller_torsion_free

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open frobenius_teichmuller_torsion_free teichmuller_frobenius_witt_identities crosscap_height_bound teichmuller_switch_bilinear_witt

open Classical in
theorem base_case_property_holds_fiber_degree_bound_chain : frobenius_teichmuller_torsion_free := by
  intro lim twisted_character_action_eisenstein_series_modular_forms p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ morphism_evaluation_at_points
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (teichmuller_switch_fn Z α γ) (teichmuller_switch_preserves_property morphism_evaluation_at_points hαγ)
  set X := b.X ()
  have hX : witt_vector_word_convergence X := twisted_character_action_eisenstein_series_modular_forms p _ _ _ X hp
  have T_lower_bound_via_x : ((X.half_module 0).map (b.log_cubed_bound ())).up = map_field_element (b.log_cubed_bound ()) (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) := by
    simp [filtration_pair.map, equivariant_zeta_structure.element_up_equals_zeta, module_map_teichmuller.span_scaled_element]
  have fibre : ∀ t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, map_field_element (b.log_cubed_bound ()) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p t) 1) (indicator_pair_def α γ j) := by
    intro t
    rw [xi_additive_decomposition fr morphism_evaluation_at_points hαγ, ← frobenius_char_p_gamma_eq b fr morphism_evaluation_at_points]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : map_field_element (b.log_cubed_bound ()) (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) =
          ξ (teichmuller_switch_fn Z α γ) (single_entry_matrix_algebraic_number_theory_minkowski () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine separation_under lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
        rwa [witt_poly_zero_eq_one, map_one, one_smul, T_lower_bound_via_x] at this
      rw [cross_ratio_0_1_explicit, map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, ← map_field_element, ← map_field_element, h0]
    · obtain ⟨c₁, hc₁⟩ := teichmuller_lift_frobenius_identity X hp hX (Units.mk0 t ht)
      refine (separation_under lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (frobenius_iterated_teichmuller_frobenius_teichmuller_torsion_free_3 (D + j) t)).symm.box (witt_congruence_pair.Le_refl (map_field_element (b.log_cubed_bound ())
        ((b.X ()).ζ (to_subspace_family ((p : ZMod (p ^ ((j : ℕ) + 1))) • single_finsupp_probabilistic_independence_bounds 1)))) le_rfl)
      have e₁ := (preserved_under_map_module_map_teichmuller_2 (b.log_cubed_bound ())).2 h₁
      rw [map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, ← map_field_element, ← map_field_element, teichmuller_map_compat, ← T_lower_bound_via_x] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have mapped_series_eq_zero_iff : single_swap_matrix_update α γ (WittVector.teichmuller p (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (1 : Matrix A A (witt_vector_over_Zp p)) = 1 := by
    ext x l
    simp [single_swap_matrix_update, matrix_sum_elim_construction, WittVector.teichmuller_zero]
  have homogeneous_multivariate_integer_lift : map_field_element (b.log_cubed_bound ()) (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) = ξ Z 1 (indicator_pair_def α γ j) := by
    rw [fibre, mapped_series_eq_zero_iff]
  have exists_units_with_galois_and_divisibility : poly_resultant (crosscap_height_bound.def_X X) = poly_resultant (ξ Z 1 (indicator_pair_def α γ j)) := by
    rw [← homogeneous_multivariate_integer_lift, map_field_element, map_preserves_module_map_teichmuller_2, ← crosscap_height_bound.X_eval_at_point, matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
  have h_inner_product_invariant : ∀ x y : (b.Ω ()).F, inner_product_form x y = inner_product_form (map_field_element (b.log_cubed_bound ()) x) (map_field_element (b.log_cubed_bound ()) y) := fun x y =>
    (finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := pairing_computation_single_vs_shift (j := j) fr morphism_evaluation_at_points hαγ
  have hsum : inner_product_form (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) +
      inner_product_form (X.coordinate_cell 0).eval_composed_with_w_nonzero (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ := by
    have H_dominates_image : inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) (X.coordinate_cell 0).up + inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) (X.coordinate_cell 0).eval_composed_with_w_nonzero ≤ 0 := by
      have := inner_add_le_right (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) (X.coordinate_cell 0).up (X.coordinate_cell 0).eval_composed_with_w_nonzero
      rwa [(X.coordinate_cell 0).H_dominates_image, inner_zero_left_normed_cone_structure_2] at this
    rw [dist_symm_normed_cone_structure (X.coordinate_cell 0).eval_composed_with_w_nonzero, h_inner_product_invariant, equivariant_zeta_structure.coordinate_cell_up_is_zeta, frobenius_twist_single_coeff b fr morphism_evaluation_at_points, homogeneous_multivariate_integer_lift, g₁]
    rw [dist_symm_normed_cone_structure, h_inner_product_invariant (X.coordinate_cell 0).up, equivariant_zeta_structure.coordinate_cell_up_is_zeta, frobenius_twist_single_coeff b fr morphism_evaluation_at_points, teichmuller_frobenius_infinity_decomposition, frobenius_twist_sum_coeff b fr morphism_evaluation_at_points, g₂] at H_dominates_image
    rw [teichmuller_frobenius_infinity_decomposition]
    linarith
  have hgen : ∃ a c : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ poly_resultant (crosscap_height_bound.def_X X) ^ 2 - inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (c : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [h_inner_product_invariant, fibre, fibre, teichmuller_pairing_formula fr morphism_evaluation_at_points hαγ (Ne.symm hc.2.2), exists_units_with_galois_and_divisibility, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := crosscap_height_bound.main_conclusion_crosscap X (teichmuller_frobenius_infinity_decomposition X) hsum hgen
  have h_valuation_bound_3 := hom_monotone (b.φ ()) (b.log_cubed_bound ()) (crosscap_height_bound.def_X X)
  refine ⟨(crosscap_height_bound.def_X X).hom (b.φ ()) (b.log_cubed_bound () Unit), ne_top_of_le_ne_top fin h_valuation_bound_3, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [quadratic_form_difference_at_alpha_gamma hαγ]
    exact (ENNReal.toReal_mono fin h_valuation_bound_3).trans dg
  · have hf : ((crosscap_height_bound.def_X X).hom (b.φ ()) (b.log_cubed_bound () Unit)).ef (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
        ξ Z (single_swap_matrix_update α γ t' 1) (indicator_pair_def α γ j) := by
      rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.hom_map_point, crosscap_height_bound.X_eval_at_point, ← map_field_element, fibre, xi_teichmuller_coeff_zero fr morphism_evaluation_at_points hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : poly_resultant (crosscap_height_bound.def_X X) ^ 2 ≤
        ((crosscap_height_bound.def_X X).hom (b.φ ()) (b.log_cubed_bound () Unit)).congruence_bound t (((crosscap_height_bound.def_X X).hom (b.φ ()) (b.log_cubed_bound () Unit)).ef t) := by
      rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.hom_map_point, matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.eval_invariant_under_hom]
      exact con t
    rw [hf, exists_units_with_galois_and_divisibility] at key
    exact key

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
