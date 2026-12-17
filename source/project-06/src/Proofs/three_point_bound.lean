import Proofs.fiber_degree_bound_chain_2
import Proofs.omega_zeta_twist

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.crosscap_height_bound

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

abbrev def_X : probabilistic_independence_bounds.linear_recurrence_and_polynomial_bounds p Ω :=
  limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.local_height X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero)

theorem X_eval_at_point (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : (def_X X).ef s = teichmuller_bernstein_twists.digit_as_fin X 0 1 s := eval_at_point_probabilistic_independence_bounds p _ _ s

private theorem support_card_eq_three : (three_point_finset p).card = 3 := by
  classical
  simp [three_point_finset]

private theorem finsum_frobenius_orbit_set (f : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → ℝ) :
    ∑ v ∈ three_point_finset p, f v = f ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) + f ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) + f ∞ := by
  classical
  simp [three_point_finset, Finset.sum_insert, add_assoc]

theorem squared_bound_at_interior_point (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (height_of_finite_family_nonneg : t ≠ 0) (height_eq_one_when_in_ring : t ≠ 1) :
    poly_resultant (def_X X) ^ 2 ≤ (def_X X).congruence_bound (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((def_X X).ef (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  have hs : ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∉ three_point_finset p := by simp [three_point_finset, height_of_finite_family_nonneg, height_eq_one_when_in_ring]
  have := ratio_bound_for_exterior_point p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.local_height X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero) (by rw [support_card_eq_three]; norm_num)
    hs 1 (by rw [support_card_eq_three]; norm_num) one_ne_zero (def_X X)
  rw [dist_self_eq_norm_sq, NNReal.coe_one, div_one, inv_one, one_smul, ← eval_at_point_probabilistic_independence_bounds] at this
  exact this


private theorem sum_of_terms_equals_squared :
    (def_X X).congruence_bound ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X.coordinate_cell 0).up + (def_X X).congruence_bound ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (teichmuller_bernstein_twists.local_height X 0 1 1) + (def_X X).congruence_bound ∞ (X.coordinate_cell 0).eval_composed_with_w_nonzero - (def_X X).sup_value = poly_resultant (def_X X) ^ 2 := by
  have H := (satisfies_admissibility p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.local_height X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero)).eq
  rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, finsum_frobenius_orbit_set, teichmuller_bernstein_twists.ternary_at_zero, teichmuller_bernstein_twists.ternary_at_one, teichmuller_bernstein_twists.ternary_at_infinity] at H
  exact H

private theorem term_at_one_le_squared :
    (def_X X).congruence_bound ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (teichmuller_bernstein_twists.local_height X 0 1 1) ≤ poly_resultant (def_X X) ^ 2 := by
  have h := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection (def_X X) ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (teichmuller_bernstein_twists.local_height X 0 1 1)
  have fib : (def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = teichmuller_bernstein_twists.local_height X 0 1 1 := by
    rw [X_eval_at_point]; exact teichmuller_bernstein_twists.at_one_equals X zero_ne_one
  have n := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (def_X X) ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  rw [fib] at h n
  rwa [dist_self_eq_norm_sq, n] at h

theorem correction_term_bounded_by_kappa (hsum : inner_product_form (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) +
      inner_product_form (X.coordinate_cell 0).eval_composed_with_w_nonzero (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ) : (def_X X).sup_value ≤ κ := by
  have e := sum_of_terms_equals_squared X
  have h0 := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection (def_X X) ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X.coordinate_cell 0).up
  have hinf := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection (def_X X) ∞ (X.coordinate_cell 0).eval_composed_with_w_nonzero
  rw [X_eval_at_point] at h0 hinf
  linarith [term_at_one_le_squared X]

theorem kappa_le_correction_from_generic_pair (hgen : ∃ a b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ poly_resultant (def_X X) ^ 2 - inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :
    κ ≤ (def_X X).sup_value := by
  obtain ⟨a, b, hab, ha0, imaginary_part_inequality, corollary_Q, hb1, hk⟩ := hgen
  have fin : (def_X X).martingale_integrable :=
    (satisfies_admissibility p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.local_height X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero)).fin
  rw [← X_eval_at_point, ← X_eval_at_point] at hk
  have mk_indexed_function := triangle_inequality_bound_probabilistic_independence_bounds p (a := ((a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (b := ((b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (by simpa using hab) ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) fin
  have mv_poly_add_coeff := squared_bound_at_interior_point X a ha0 imaginary_part_inequality
  have tuple_x := squared_bound_at_interior_point X b corollary_Q hb1
  have box := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.additive_inequality (def_X X) ((a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 0
    ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ⊞₂ (def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.zero_element_evaluation_continuity_lipschitz, zero_add, add2_comm 0, infop_zero_right] at box
  have h_eval_bound_3 := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection (def_X X) ((a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ⊞₂ (def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  have self := inner_product_identities.inner_infop_first_arg ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  have iterate_99 : poly_resultant ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = poly_resultant (def_X X) := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ _
  have c1 := dist_symm_normed_cone_structure (def_X X) (matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p)
    ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ⊞₂ (def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
  have c2 := dist_symm_normed_cone_structure ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ⊞₂ (def_X X).ef (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  have h_norm_sq_eq : poly_resultant ((def_X X).ef (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ 2 = poly_resultant (def_X X) ^ 2 := by rw [iterate_99]
  linarith

theorem crosscap_inequality_bound (hsum : inner_product_form (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) +
      inner_product_form (X.coordinate_cell 0).eval_composed_with_w_nonzero (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ) (main_theorem_assembly_3 : κ ≤ (def_X X).sup_value) :
    poly_resultant (def_X X) ^ 2 ≤
      (def_X X).congruence_bound ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
  have e := sum_of_terms_equals_squared X
  have h0 := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection (def_X X) ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X.coordinate_cell 0).up
  have hinf := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection (def_X X) ∞ (X.coordinate_cell 0).eval_composed_with_w_nonzero
  rw [X_eval_at_point] at h0 hinf
  rw [X_eval_at_point, teichmuller_bernstein_twists.at_one_equals X zero_ne_one]
  linarith

open Classical in
private def rmk_dual : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

open Classical in
private theorem mobius_negation_action_finite (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : (rmk_dual : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) • ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
    ((1 - t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  simp [rmk_dual, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem mobius_negation_action_infinity : (rmk_dual : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) • (∞ : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = ∞ := by
  simp [rmk_dual, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem equivariance_under_negation
    (hinf : X.a (teichmuller_bernstein_twists.def_g_ab p m 0 1) • teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) :
    (def_X X).F_gl_action_compat rmk_dual =
      (def_X X).hom (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.log_cubed_bound (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit) := by
  refine matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.gl_action_on_point, mobius_negation_action_infinity, matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.hom_map_point, X_eval_at_point]; exact hinf.symm
  | coe t =>
    rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.gl_action_on_point, mobius_negation_action_finite, matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.hom_map_point, X_eval_at_point, X_eval_at_point]
    exact (teichmuller_bernstein_twists.symmetry_under_complement_teichmuller_bernstein_twists_3 X zero_ne_one t).symm

open Classical in
private theorem cross_ratio_zero_equals_one
    (hinf : X.a (teichmuller_bernstein_twists.def_g_ab p m 0 1) • teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) :
    (def_X X).congruence_bound ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      (def_X X).congruence_bound ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
  have e := equivariance_under_negation X hinf
  have pair_zero_eq_encode_decode_state : (rmk_dual (p := p)) • ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
    rw [mobius_negation_action_finite, sub_zero]
  have ms := (matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.gl_action_invariance_martingale_evaluation_projection_properties_2 (def_X X) (def_X X) ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    ((def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (rmk_dual (p := p))).2.2
  have fib : (def_X X).ef ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      finite_strict_complete_distance.cone_maps_to_cone (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.log_cubed_bound (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit)
        ((def_X X).ef ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
    rw [← matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.hom_map_point, ← e, matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.gl_action_on_point, pair_zero_eq_encode_decode_state]
  rw [pair_zero_eq_encode_decode_state, e] at ms
  have key : matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.congruence_bound ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (finite_strict_complete_distance.cone_maps_to_cone (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.log_cubed_bound (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit)
        ((def_X X).ef ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))))
      ((def_X X).hom (X.act.hom (teichmuller_bernstein_twists.def_g_ab p m 0 1)) (X.act.log_cubed_bound (teichmuller_bernstein_twists.def_g_ab p m 0 1) Unit)) =
      (def_X X).congruence_bound ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((def_X X).ef ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :=
    matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.eval_invariant_under_hom _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem submodule_inf_trivial_one : to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ⊓ to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : finsupp_zmod_p_pow p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem submodule_inf_trivial_shifted : to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ⊓ to_subspace_family ((p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : finsupp_zmod_p_pow p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem submodule_sup_shift_identity : to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ⊔ to_subspace_family ((p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1)) =
    to_subspace_family (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) ⊔ to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem infinity_fixed_by_group_action
    (hinf : teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0))) :
    X.a (teichmuller_bernstein_twists.def_g_ab p m 0 1) • teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ := by
  have fg := fun v : finsupp_zmod_p_pow p m => (Or.inl (Submodule.fg_span_singleton v) : fg_or_eventually (to_subspace_family v))
  rw [hinf, val_preserving_equiv_subgroup.smul_sup_2, X.action_on_zeta_equiv _ (fg _), X.action_on_zeta_equiv _ (fg _), equiv_map_commute, equiv_map_commute, map_smul,
    teichmuller_bernstein_twists.g_ab_maps_a zero_ne_one, teichmuller_bernstein_twists.g_ab_maps_b zero_ne_one]
  have neg : to_subspace_family (-single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) = to_subspace_family (single_finsupp_probabilistic_independence_bounds 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.f_is_additive.mod _ _ (fg _) (fg _), X.f_is_additive.mod _ _ (fg _) (fg _), submodule_inf_trivial_one, submodule_inf_trivial_shifted, submodule_sup_shift_identity]

theorem main_conclusion_crosscap
    (hinf : teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞ = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ X.ζ (to_subspace_family ((p : ZMod (p ^ (m + 1))) • single_finsupp_probabilistic_independence_bounds 0)))
    (hsum : inner_product_form (X.coordinate_cell 0).up (teichmuller_bernstein_twists.digit_as_fin X 0 1 ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) +
      inner_product_form (X.coordinate_cell 0).eval_composed_with_w_nonzero (teichmuller_bernstein_twists.digit_as_fin X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ poly_resultant (def_X X) ^ 2 - inner_product_form (teichmuller_bernstein_twists.digit_as_fin X 0 1 (a : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (teichmuller_bernstein_twists.digit_as_fin X 0 1 (b : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :
    (def_X X).martingale_integrable ∧ (def_X X).sup_value ≤ κ ∧
      ∀ t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, poly_resultant (def_X X) ^ 2 ≤ (def_X X).congruence_bound (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((def_X X).ef (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  have main_theorem_assembly_3 := kappa_le_correction_from_generic_pair X hgen
  refine ⟨(satisfies_admissibility p (three_point_finset p) (one_point_case_split_module_map_teichmuller (X.coordinate_cell 0).up (teichmuller_bernstein_twists.local_height X 0 1 1) (X.coordinate_cell 0).eval_composed_with_w_nonzero)).fin,
    correction_term_bounded_by_kappa X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [cross_ratio_zero_equals_one X (infinity_fixed_by_group_action X hinf)]
    exact crosscap_inequality_bound X hsum main_theorem_assembly_3
  by_cases h1 : t = 1
  · subst h1
    exact crosscap_inequality_bound X hsum main_theorem_assembly_3
  exact squared_bound_at_interior_point X t h0 h1

end Omega
end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.crosscap_height_bound
