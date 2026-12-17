import Proofs.eigenspace_span_cases
import Proofs.bounded_complexity_transfer
import Proofs.lie_adjoint_bounds
import Proofs.counting_bound_lie_lift

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
open almost_complex_lattice_automorphic gl_scaling_invariance integer_matrix_properties lie_adjoint_and_bilinear_forms
open matrix_quadratic_form_bounds (fin_g_coproduct)
variable {R R' j k : ℕ} {P : ℕ → Prop}

theorem exists_le_A_k_R.up (h : exists_le_A_k_R j R P) (e : j ≤ k := by decide) : triangular_action_conditions (A k R) P := h.imp fun _ h => ⟨gl_scaling_invariance.up h.1 e, h.2⟩
theorem triangular_action_conditions.le (h : triangular_action_conditions R P) (e : R ≤ R') : triangular_action_conditions R' P := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem iterate_bound_by_F_independence_tower {F : ℕ → ℕ} (g : fast_growing_structure F) (k R : ℕ) : A (9 * k) R ≤ F^[k] R := by
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_composition_law_bounded_growth_height_transcendence]
    exact (g.le _).trans (g.mono i)
theorem card_eq_double (g : ℕ) : Fintype.card (fin_g_coproduct g) = g + g := by simp
theorem from_many_hypotheses {S : zeta_measure_structure} (f : pair_nb_condition S) (sg : def_finite_stratification) (B : growth_param_conditions R) {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} (n : D.n ≤ R) (d : (transpose_relation D.L ℤ).det.natAbs ≤ R)
    (h : g ≤ R) : exists_le_A_k_R 60 R (apply_bounded_degree_extension_to_D_g S D g) := by
  obtain ⟨a2, l1, choice_q_H_pi_bound, -, -, -, -, -, -, cancellation_mod_three, -, -, a3, fourier_transform_sum_b_identity, c2, f1⟩ := f.component_x
  obtain ⟨le_H_plus_one_times_pi, field_descent_valuation_3, t_is_divisible_by_p, -, unit_l_adic_element, opaque_implication_3, component_x, -⟩ := f.xs
  have height_zero_real := quaternionic_adjoin_extension.trivial_from l1
  have r1 := quaternionic_adjoin_extension.trivial_prop_assertion_3 l1 le_H_plus_one_times_pi
  have i : Fintype.card (fin_g_coproduct g) ≤ A 1 R := (card_eq_double g).trans_le (gl_scaling_invariance.ad B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h))
  have G : 4 * Fintype.card (fin_g_coproduct g) ≤ A 2 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) i
  have z := sg _ _ (gl_scaling_invariance.tower_one_lower_bound B) G
  rw [A_composition_law_bounded_growth_height_transcendence] at z
  have B' := gl_scaling_invariance.tower_one_lower_bound (j := 9 + 2) B
  have := complexity_transfer_20 (gl_scaling_invariance.tower_one_lower_bound (j := 20) B') l1 component_x r1 (quaternionic_adjoin_extension.algebraic_property_transfer_quaternionic_adjoin_extension (quaternionic_adjoin_extension.make_model_from_predicate l1)) rfl (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (gl_scaling_invariance.up G))
    (local_data_structure_weight_decomposition_proximity.level9_case1 B' l1 field_descent_valuation_3 height_zero_real r1 D (gl_scaling_invariance.up i)).up (polynomial_bound_lie_element.theorem_X_main B' a2 l1 le_H_plus_one_times_pi field_descent_valuation_3 height_zero_real r1 D z.io (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer d))
    (level9_case2 B' l1 height_zero_real r1 (quaternionic_adjoin_extension.make_model_from_predicate l1) D z.io).up (intertwining_algebraic_properties.bounded_complexity_9 B' r1 (etale_lifting.div_p_in_V integral_extension_automorphism.structure_block_decomposition.c_vertex_element) arith_frobenius_at_existence_holds D z.io).up
    (adic_convergence_intertwining.property_case_9_with_S_D B' a3 opaque_implication_3 t_is_divisible_by_p unit_l_adic_element r1 S D z).up (property_case_20 B' l1 choice_q_H_pi_bound cancellation_mod_three z) (property_case_10 B' l1 choice_q_H_pi_bound fourier_transform_sum_b_identity c2 f1 z).up
  exact this.imp fun _ h => ⟨gl_scaling_invariance.up (h.1.trans_eq (A_composition_law_bounded_growth_height_transcendence.trans A_composition_law_bounded_growth_height_transcendence)), h.2⟩
theorem scaled_sum_in_span {S : zeta_measure_structure} (f : pair_nb_condition S) (sg : def_finite_stratification) (B : growth_param_conditions R) {g : ℕ} (h : g ≤ R) : exists_le_A_k_R 45 R (uniform_lie_bound_application g) := by
  obtain ⟨-, l1, choice_q_H_pi_bound, choice_cp_log_q_bound, le_H_plus_one_times_pi, galois_gl_finite_fiber_3, field_descent_valuation_3, lie_algebra_decomp, action_preserves_subspace_and_rank, -, -, a1, -, fourier_transform_sum_b_identity, c2, f1⟩ := f.component_x
  have G : height_growth_structure g ≤ A 3 R := by
    rw [height_growth_structure, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_eq_double]
    exact gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ad B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by simp)))
  exact (property_case_30 (gl_scaling_invariance.tower_one_lower_bound (gl_scaling_invariance.tower_one_lower_bound B)) l1 choice_q_H_pi_bound choice_cp_log_q_bound le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 lie_algebra_decomp action_preserves_subspace_and_rank a1 fourier_transform_sum_b_identity c2 f1 (sg _ _ (gl_scaling_invariance.tower_one_lower_bound B) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h)) (sg _ _ (gl_scaling_invariance.tower_one_lower_bound B) G)).imp
    fun _ h => ⟨gl_scaling_invariance.up (h.1.trans_eq (A_composition_law_bounded_growth_height_transcendence.trans A_composition_law_bounded_growth_height_transcendence)), h.2⟩

theorem iterate_ninety_eight_property (kf : K.bounded_set_finiteness) (approx_norm : bounded_B_for_all_eps) (sg : def_finite_stratification) {F : ℕ → ℕ} {S : zeta_measure_structure} (f : pair_nb_condition S) (to_onnf_abbrev : fast_growing_structure F) (lc : equivariant_pair_congruence.bounded_degree_bound_property_equivariant_pair_congruence F) :
    bounded_complexity_property_master_hypotheses_and_witness_extraction S F^[98] := fun D U₀ R B i e => by
  obtain ⟨a2, l1, choice_q_H_pi_bound, -, -, -, -, -, -, -, base, a1, -, fourier_transform_sum_b_identity, c2, f1⟩ := f.component_x
  obtain ⟨le_H_plus_one_times_pi, field_descent_valuation_3, -, t1, unit_l_adic_element, -, -, property_S_holds_variant, gen⟩ := f.xs
  obtain ⟨dvd_map, ne, twisted_coeval_term, is_evaluation_lift_propagation, galois_discriminant_cond, existence_of_l_adic_element_result, log, centralizer_idempotent_decomp, auxiliary_implication_spectral_bounds_and_nilpotency, mk, x⟩ := f.e
  have n := i.sz.1
  have d := determinant_nat_abs B i.sz
  obtain ⟨c_k_in_T, t, tor⟩ := structure_morphism_data.surjectivity_bound B dvd_map ne twisted_coeval_term is_evaluation_lift_propagation galois_discriminant_cond existence_of_l_adic_element_result x kf approx_norm a2 log centralizer_idempotent_decomp auxiliary_implication_spectral_bounds_and_nilpotency mk adjoin_generator_property_holds arith_frobenius_at_existence_holds (structure_idempotent_commutation.height_sum_le_bounded_arithmetic_instances_3 a2) property_S_holds_variant gen i e
  obtain ⟨c_i_in_E, e₀, twisted_eval_hom⟩ := e.1
  obtain ⟨c₀, c₁, trace_zero_sl2_subalgebra⟩ : exists_le_A_k_R 5 R (from_master_hypotheses_and_witness_extraction_2 D) := ⟨_, gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.A_factorial_bound B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n)) (gl_scaling_invariance.ad B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))),
    fun y m => let ⟨_, h⟩ := structure_idempotent_commutation.height_sum_le_bounded_arithmetic_instances_3 a2 D; ⟨(h y m).1, (h y m).2.1, structure_idempotent_commutation.factorial_bound_orthogonal_complement_and_adjoint_decomposition a2 D y m, (h y m).2.2.2⟩⟩
  have re := (exponential_bound_integer_matrix_properties W.weyl_element a2 le_H_plus_one_times_pi field_descent_valuation_3 D).2
  have r : 4 * ((D.n + 1) ^ D.n * 2) ≤ A 40 R :=
    gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.ad B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))
  have B₁ := gl_scaling_invariance.tower_one_lower_bound (j := 60) (gl_scaling_invariance.tower_one_lower_bound (j := 40) B)
  have u : ∀ {a}, a ≤ A 40 R → a ≤ A 45 (A 60 (A 40 R)) := fun h => gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h)
  have v : ∀ {a}, a ≤ A 45 (A 60 (A 40 R)) → a ≤ F (A 45 (A 60 (A 40 R))) := fun h => (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h).trans (to_onnf_abbrev.le _)
  have B₀ : growth_param_conditions _ := v (gl_scaling_invariance.tower_one_lower_bound B₁)
  obtain ⟨combined_param, a₀, ad_orthogonality⟩ := Ab.main_counting_bound_counting_bounds_and_lie_subalgebra_lifts B₀ l1 choice_q_H_pi_bound base a1 fourier_transform_sum_b_identity c2 f1 le_H_plus_one_times_pi field_descent_valuation_3 t1 arith_frobenius_at_existence_holds unit_l_adic_element gen trace_zero_sl2_subalgebra re twisted_eval_hom tor (field_containment_structure.predicate_equivalence arith_frobenius_at_existence_holds gen tor)
    (fun g h => from_many_hypotheses f sg (gl_scaling_invariance.tower_one_lower_bound B) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n) (gl_scaling_invariance.up d) (h.trans r)) (fun g h => triangular_action_conditions.le (scaled_sum_in_span f sg B₁ h) (v le_rfl))
    (fun g h => lc D.n D.L (fin_g_coproduct g) c₀ _ (gl_scaling_invariance.tower_one_lower_bound B₁) (u (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n)) (fun a b c => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast u (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (i.sz.2 a b c))) ((card_eq_double g).trans_le (gl_scaling_invariance.ad B₁ (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h))) (u (gl_scaling_invariance.up c₁))
      ⟨_, D.mem⟩) (v (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (v (u (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer e₀))) (v (u t)) (v (u t)) (v (u (gl_scaling_invariance.up d)))
  refine ⟨_, le_trans (b := A (9 * 4) (F (A 45 (A 60 (A 40 R))))) ?_ ?_, additive_bound_lie_adjoint_and_bilinear_forms trace_zero_sl2_subalgebra twisted_eval_hom (combined_bound_lie_adjoint_and_bilinear_forms arith_frobenius_at_existence_holds trace_zero_sl2_subalgebra tor) ad_orthogonality⟩
  · have n := v (u (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n))
    have c := v (u (gl_scaling_invariance.up c₁))
    exact gl_scaling_invariance.ad (j := 35) B₀ (gl_scaling_invariance.ad B₀ (gl_scaling_invariance.ad B₀ (gl_scaling_invariance.filter_mul_step B₀ (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)) (gl_scaling_invariance.filter_mul_step B₀ (gl_scaling_invariance.filter_mul_step B₀ (gl_scaling_invariance.A_factorial_bound B₀ (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n)) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ (gl_scaling_invariance.ad B₀ (gl_scaling_invariance.filter_mul_step B₀ (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c)
      (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (v (u (gl_scaling_invariance.up d)))))) (gl_scaling_invariance.filter_mul_step B₀ (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))
        (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (v (u t))))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (v (u (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer e₀))))) (gl_scaling_invariance.up a₀)
  · rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence]
    refine (iterate_bound_by_F_independence_tower to_onnf_abbrev 4 _).trans ((to_onnf_abbrev.mono.iterate 4 (to_onnf_abbrev.mono ((A_monotone_lie_algebra_determinant_bounds (by decide)).trans (iterate_bound_by_F_independence_tower to_onnf_abbrev 93 R)))).trans_eq ?_)
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]
end fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
