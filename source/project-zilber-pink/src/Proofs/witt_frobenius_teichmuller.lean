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

theorem hom_monotone {M M' : finite_strict_complete_distance.{0} (positive_valuation_set p)} {Λ : matrix_step_filtration_foundations.chain_threshold_structure (positive_valuation_set p)} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ)
    (c : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth Λ M) : (c.hom φ (hφ Unit)).cyclic_vector_property_cartan_subalgebra_spectral ≤ c.cyclic_vector_property_cartan_subalgebra_spectral :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
    exact matrix_step_filtration_foundations.transfer_structure_embedding_tower_proportionality.hom_decreases_norm _ _ _

theorem frobenius_iterated_teichmuller_frobenius_teichmuller_torsion_free_2 (k : ℕ) (u : positive_valuation_set p) :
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

theorem frobenius_iterated_teichmuller_frobenius_teichmuller_torsion_free_3 (k : ℕ) (t : positive_valuation_set p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (inverse_iterate_frobenius k t)) = WittVector.teichmuller p t := by
  rw [frobenius_iterated_teichmuller_frobenius_teichmuller_torsion_free_2, inverse_iterate_frobenius, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem separation_under (lim : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {x y : M.F} (h : cauchy_seq_witt_vector p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using witt_congruence_pair.identity_2 x le_rfl⟩ h

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.frobenius_teichmuller_torsion_free

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open frobenius_teichmuller_torsion_free teichmuller_frobenius_witt_identities crosscap_height_bound teichmuller_switch_bilinear_witt

open Classical in
theorem base_case_property_holds_fiber_degree_bound_chain : frobenius_teichmuller_torsion_free := by
  intro lim jet_universe_contains_special_set p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (teichmuller_switch_fn Z α γ) (teichmuller_switch_preserves_property one_point_weighted_sum_probabilistic_independence_bounds hαγ)
  set X := b.X ()
  have hX : witt_vector_word_convergence X := jet_universe_contains_special_set p _ _ _ X hp
  have le_R_implies_le_E : ((X.lift_additivity_formula 0).map (b.theta_log_map ())).up = transported_element (b.theta_log_map ()) (X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))) := by
    simp [filtration_pair.map, equivariant_zeta_structure.up_lift_formula, module_map_teichmuller.height_inv_real_le_two]
  have fibre : ∀ t : positive_valuation_set p, transported_element (b.theta_log_map ()) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (t : OnePoint (positive_valuation_set p))) =
      ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p t) 1) (indicator_pair_def α γ j) := by
    intro t
    rw [xi_additive_decomposition fr one_point_weighted_sum_probabilistic_independence_bounds hαγ, ← frobenius_char_p_gamma_eq b fr one_point_weighted_sum_probabilistic_independence_bounds]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : transported_element (b.theta_log_map ()) (X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))) =
          ξ (teichmuller_switch_fn Z α γ) (single_entry_matrix_algebraic_number_theory_minkowski () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine separation_under lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
        rwa [witt_unitary_product_at_zero, map_one, one_smul, le_R_implies_le_E] at this
      rw [cross_ratio_0_1_explicit, transported_element, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, ← transported_element, ← transported_element, h0]
    · obtain ⟨c₁, hc₁⟩ := teichmuller_lift_frobenius_identity X hp hX (Units.mk0 t ht)
      refine (separation_under lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (frobenius_iterated_teichmuller_frobenius_teichmuller_torsion_free_3 (D + j) t)).symm.box (witt_congruence_pair.identity_2 (transported_element (b.theta_log_map ())
        ((b.X ()).ζ (closure_transfer_across_spans ((p : ZMod (p ^ ((j : ℕ) + 1))) • single_finsupp_probabilistic_independence_bounds 1)))) le_rfl)
      have e₁ := (transported_distance_eq (b.theta_log_map ())).2 h₁
      rw [transported_element, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, ← transported_element, ← transported_element, teichmuller_map_compat, ← le_R_implies_le_E] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have mapped_series_eq_zero_iff : single_swap_matrix_update α γ (WittVector.teichmuller p (0 : positive_valuation_set p)) (1 : Matrix A A (witt_vector_over_Zp p)) = 1 := by
    ext x l
    simp [single_swap_matrix_update, matrix_sum_elim_construction, WittVector.teichmuller_zero]
  have homogeneous_multivariate_integer_lift : transported_element (b.theta_log_map ()) (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) = ξ Z 1 (indicator_pair_def α γ j) := by
    rw [fibre, mapped_series_eq_zero_iff]
  have exists_units_with_galois_and_divisibility : p_adic_norm_formula (crosscap_height_bound.base_structure_exists X) = p_adic_norm_formula (ξ Z 1 (indicator_pair_def α γ j)) := by
    rw [← homogeneous_multivariate_integer_lift, transported_element, norm_preserved_under_map_module_map_teichmuller, ← crosscap_height_bound.eq_star, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
  have h_inner_product_invariant : ∀ x y : (b.Ω ()).F, fin_sum_inclusion x y = fin_sum_inclusion (transported_element (b.theta_log_map ()) x) (transported_element (b.theta_log_map ()) y) := fun x y =>
    (finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := pairing_computation_single_vs_shift (j := j) fr one_point_weighted_sum_probabilistic_independence_bounds hαγ
  have hsum : fin_sum_inclusion (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p))) +
      fin_sum_inclusion (X.coordinate_cell 0).bounded_of_succ (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ := by
    have weight_inverse_exists : fin_sum_inclusion (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) (X.coordinate_cell 0).up + fin_sum_inclusion (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) (X.coordinate_cell 0).bounded_of_succ ≤ 0 := by
      have := additive_pairing (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) (X.coordinate_cell 0).up (X.coordinate_cell 0).bounded_of_succ
      rwa [(X.coordinate_cell 0).weight_inverse_exists, inner_zero_right_normed_cone_structure_3] at this
    rw [hermitian_trace_form_symmetric (X.coordinate_cell 0).bounded_of_succ, h_inner_product_invariant, equivariant_zeta_structure.coordinate_cell_up_is_zeta, frobenius_twist_single_coeff b fr one_point_weighted_sum_probabilistic_independence_bounds, homogeneous_multivariate_integer_lift, g₁]
    rw [hermitian_trace_form_symmetric, h_inner_product_invariant (X.coordinate_cell 0).up, equivariant_zeta_structure.coordinate_cell_up_is_zeta, frobenius_twist_single_coeff b fr one_point_weighted_sum_probabilistic_independence_bounds, teichmuller_frobenius_infinity_decomposition, frobenius_twist_sum_coeff b fr one_point_weighted_sum_probabilistic_independence_bounds, g₂] at weight_inverse_exists
    rw [teichmuller_frobenius_infinity_decomposition]
    linarith
  have hgen : ∃ a c : positive_valuation_set p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ p_adic_norm_formula (crosscap_height_bound.base_structure_exists X) ^ 2 - fin_sum_inclusion (teichmuller_bernstein_twists.digit_as_fin X 0 1 (a : positive_valuation_set p)) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (c : positive_valuation_set p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (positive_valuation_set p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (positive_valuation_set p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [h_inner_product_invariant, fibre, fibre, teichmuller_pairing_formula fr one_point_weighted_sum_probabilistic_independence_bounds hαγ (Ne.symm hc.2.2), exists_units_with_galois_and_divisibility, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := crosscap_height_bound.main_conclusion_crosscap X (teichmuller_frobenius_infinity_decomposition X) hsum hgen
  have h_valuation_bound_5 := hom_monotone (b.φ ()) (b.theta_log_map ()) (crosscap_height_bound.base_structure_exists X)
  refine ⟨(crosscap_height_bound.base_structure_exists X).hom (b.φ ()) (b.theta_log_map () Unit), ne_top_of_le_ne_top fin h_valuation_bound_5, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [quadratic_form_difference_at_alpha_gamma hαγ]
    exact (ENNReal.toReal_mono fin h_valuation_bound_5).trans dg
  · have hf : ((crosscap_height_bound.base_structure_exists X).hom (b.φ ()) (b.theta_log_map () Unit)).box_sum_over_finite_set (t : OnePoint (positive_valuation_set p)) =
        ξ Z (single_swap_matrix_update α γ t' 1) (indicator_pair_def α γ j) := by
      rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_app_unit, crosscap_height_bound.eq_star, ← transported_element, fibre, xi_teichmuller_coeff_zero fr one_point_weighted_sum_probabilistic_independence_bounds hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : p_adic_norm_formula (crosscap_height_bound.base_structure_exists X) ^ 2 ≤
        ((crosscap_height_bound.base_structure_exists X).hom (b.φ ()) (b.theta_log_map () Unit)).derivation_image t (((crosscap_height_bound.base_structure_exists X).hom (b.φ ()) (b.theta_log_map () Unit)).box_sum_over_finite_set t) := by
      rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_app_unit, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.beta_homomorphism_invariance]
      exact con t
    rw [hf, exists_units_with_galois_and_divisibility] at key
    exact key

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
