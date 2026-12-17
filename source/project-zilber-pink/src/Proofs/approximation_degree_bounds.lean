import Proofs.lie_module_cardinality

set_option autoImplicit false

noncomputable section
namespace good_triples_height.P
open matrix_quadratic_form_bounds theta_series_lie_algebra Matrix Complex MvPolynomial
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht scaling_factor_existence minimal_height_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] approximation_growth_bounds.E
variable {g r M R : ℕ}

theorem extend_v_to_sum_type (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {p : triplet_structure (g + r)} (hp : p ∈ extended_siegel_domain g r) {n N : ℕ}
    (h : D.bound_predicate (D.closure_transfer_across_spans p) n) (hn : n ≤ N) : ∃ 𝔥, theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals (0 : triplet_structure (0 + 0)) p) ∧ spectral_gap_data 𝔥 N ∧
      ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals (0 : triplet_structure (0 + 0)) T) → T ∈ D.closure_transfer_across_spans p := by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : triplet_structure (g + r) → triplet_structure (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ witness_lie : Lie (g' + r'),
        (∀ T, theta_series_lie_algebra.good_sequence_properties witness_lie (β T) ↔ theta_series_lie_algebra.good_sequence_properties 𝔥 T) ∧ ∀ N, spectral_gap_data 𝔥 N → spectral_gap_data witness_lie N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = box_add_rearrangement 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [box_add_rearrangement]
  obtain ⟨𝔥, T₀, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := h
  obtain ⟨γ, bound_iterated, T, k_leq_R_bound, rfl⟩ := iterate_ack_four_le_ack_six.le (element_in_closure _ (y_in _ hp))
  obtain ⟨𝔨, card_le_two_pow_T⟩ := exists_equivariant_conjugate G γ 𝔥
  obtain ⟨block_matrix_assembly, -, le_two_pow_T⟩ := approx_trace_zero G l (bounded_element_satisfies_condition l bound_iterated) card_le_two_pow_T
  obtain ⟨-, poly_struct_invariance, p_adic_quotient_comp, -⟩ := le_two_pow_T T k_leq_R_bound.1
  obtain ⟨witness_lie, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (combine_integrals 0) (fun T i j => by simp [e, combine_integrals]) 𝔨
  replace poly_struct_invariance := poly_struct_invariance (a_le_t_minus_invR_times_J_with_Q.kernel_membership_iff_stability.1 k_leq_R_bound)
  refine ⟨witness_lie, (c1 _).2 poly_struct_invariance, c2 _ (counting_function_monotone_in_k (block_matrix_assembly _ ackermann_bound_by_A) hn), fun T' _ h => ?_⟩
  obtain ⟨T', abs_le_one_cases, rfl⟩ := p_adic_quotient_comp.ge (poly_struct_invariance.kernel_membership_iff_stability.2 ((c1 _).1 h))
  exact iterate_ack_four_le_ack_six.ge ⟨γ, bound_iterated, T', a_le_t_minus_invR_times_J_with_Q.equivalence_of_members (a_le_t_minus_invR_times_J_with_Q.kernel_membership_iff_stability.1 k_leq_R_bound) ▸ abs_le_one_cases, rfl⟩

theorem sd_bounded_by_dim (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲} (al : D.polynomial_data_structure) {p : triplet_structure (g + r)} (hp : p ∈ extended_siegel_domain g r) :
    D.good_dim (D.closure_transfer_across_spans p) < (g + r) ^ 2 + 1 := by
  obtain ⟨𝔭, a, b⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  have c := lie_ideal_monotone (show combined_lie_algebra 𝔲 p ≤ 𝔭 from fun A h =>
    (a A).2 ((((l.orbit_stabilizer_axioms_2 g r).2.2 p hp).2.2.2.2.2 𝔲 D.symm).1.2.1 A h)) p
  have d := cell_lifting_data.degree_plus_finrank_identity_for_torus l al hp
  rw [(b p hp).2.2, mul_add, mul_one, ← sq] at c
  have := Nat.le_self_pow two_ne_zero (g + r)
  omega

theorem solve {n C Y U X N : ℝ} {c : ℕ} (c0 : 0 < c) (n1 : 1 ≤ n) (C0 : 0 ≤ C) (triangular_action_conditions : 0 ≤ N) (covering_property_fast_growing_bounds_algebraic : 0 ≤ Y) (hN : N ≤ Y ^ c)
    (h : n ≤ C * N ^ (1 / ((2 * c : ℕ) : ℝ))) (hY : Y ≤ n * (U * X)) : n ≤ C ^ 2 * (U * X) := by
  have z0 : 0 ≤ N ^ (1 / ((2 * c : ℕ) : ℝ)) := Real.rpow_nonneg triangular_action_conditions _
  have integer_matrix_one : (N ^ (1 / ((2 * c : ℕ) : ℝ))) ^ 2 ≤ Y := (pow_le_pow_iff_left₀ (by positivity) covering_property_fast_growing_bounds_algebraic c0.ne').1 (by
    rwa [← pow_mul, one_div, Real.rpow_inv_natCast_pow triangular_action_conditions (by omega)])
  refine le_of_mul_le_mul_left ?_ (show 0 < n by linarith)
  nlinarith [pow_le_pow_left₀ (by linarith) h 2, mul_le_mul_of_nonneg_left (integer_matrix_one.trans hY) (sq_nonneg C)]

theorem implies_from_lie_module_parameters (H : good_element_structure_graded_factorization_step) : main_conjunction_of_hypotheses_good_triples_height := by
  intro h_mu_property iso finite_ideal_generator_completeness_group_representation_bounds auxiliary_result_J main_nilpotency_result arithmetic_condition_from_level_orbit_closure_and_subspace_codimension main_result_bounded_integer_lifts_and_rational_submodules_3 h_conclusion g M lv r 𝔲 D R nilpotent_vector_in_span μ hμ 𝒢 h𝒢 a d t ar p hp h_lie_preserved excluded_index
  classical
  have cl : ∀ s, submodule_weight_bounds g r M s := fun s => by
    induction s with
    | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ s ih => exact approximate_function H h_mu_property iso finite_ideal_generator_completeness_group_representation_bounds arithmetic_condition_from_level_orbit_closure_and_subspace_codimension main_result_bounded_integer_lifts_and_rational_submodules_3 h_conclusion lv ih
  obtain ⟨tower_one_lower_bound, transfer_relation_at_N⟩ := bound_implies_positive_and_le lv nilpotent_vector_in_span.1
  have nine_implies_seven_good_params := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  have al := H.alg g M lv r 𝔲 D
  obtain ⟨a1, a2, t0⟩ := bounded_pred_decompose H.h0 ar
  obtain ⟨integer_matrix_one, -⟩ := factorization_exponent_stability_result H.h0 (n := 2 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((2 * M ^ 2 : ℕ) : ℂ)) = epsilon_M M by rw [epsilon_M]; push_cast; rfl] at integer_matrix_one
  obtain ⟨k, _, matrix_right_inverse, matrix_left_inverse⟩ := a1.elim integer_matrix_one
  have := height_bounds_and_theta_series_approximation.adjoin_preserves_number_field k h_lie_preserved
  have fin := (height_bounds_and_theta_series_approximation.conjugates_finite_bounded_by_finrank k _ (height_bounds_and_theta_series_approximation.eta_in_adjoin_extension k (scaling_factor_existence (D.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (height_bounds_and_theta_series_approximation.compatible_data k (scaling_factor_existence (D.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim a (scaling_factor_existence (D.θ p))) (n * (d * (2 * M ^ 2))) := ⟨_, this, (height_bounds_and_theta_series_approximation.adjoin_finrank_bounded_by_conjugate_count
    (fun L c => (H.G.f.subfield_automorphism_ext L c).1) k h_lie_preserved hn.ge).trans (Nat.mul_le_mul_left n matrix_right_inverse), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (matrix_left_inverse (.inl i)), height_bounds_and_theta_series_approximation.eta_in_adjoin_extension k _ i]⟩
  have hb := cl _ 𝔲 D R nilpotent_vector_in_span μ hμ 𝒢 h𝒢 a _ t p hp t0 a2 dg excluded_index (sd_bounded_by_dim H.l al hp.1)
  obtain ⟨U, hU⟩ : ∃ U, U = E 45 (E (600 * ((g + r) ^ 2 + 1)) R) := ⟨_, rfl⟩
  have lR := approximation_growth_bounds.E_geq_R_monotone_lower_bound (600 * ((g + r) ^ 2 + 1)) R
  have scaled_composite_construction : ∀ {x}, x ≤ E 45 R → x ≤ U := fun h => (h.trans (approximation_growth_bounds.E_monotone 45 lR)).trans_eq hU.symm
  have dense_approximation_module_transfer := scaled_composite_construction (approximation_growth_bounds.E_geq_R_monotone_lower_bound 45 R)
  have prob_ind_bounds := tower_one_lower_bound.mono dense_approximation_module_transfer
  have double_submodule_via_product : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) prob_ind_bounds
  have mU : ((2 * M ^ 2 : ℕ) : ℝ) ≤ U :=
    Nat.cast_le.2 (scaled_composite_construction (approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum tower_one_lower_bound (Le.mono (j := 3) (Le.mul Le.rational_num_bound (Le.pow (Le.le_of_le_R transfer_relation_at_N) Le.rational_num_bound))))))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * (2 * M ^ 2)) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_self_of_nhds : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have span_of_pair : (2 : ℝ) ≤ d + t + 2 := by linarith
  have eigenvalue_condition_pullback : ((n * (d * (2 * M ^ 2)) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have homogeneous_valuation_norm_bounds : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * (2 * M ^ 2)))]
  have algebra_tower_analytic_eval : Y ≤ n * (U * (d + t + 2)) := by
    have bound_iterated : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right bound_iterated (show 0 ≤ t + 2 by linarith)]
  have cast_to_complex : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ extended_siegel_domain g r, (scaling_factor_existence (D.θ p') = fun i => σ (scaling_factor_existence (D.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.bound_predicate (D.closure_transfer_across_spans p') N := fun σ p' m e => by
    have w := nat_poly_bound_growth_bound_predicates prob_ind_bounds homogeneous_valuation_norm_bounds (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (show E (600 * ((g + r) ^ 2 + 1)) R ≤ U from (approximation_growth_bounds.E_geq_R_monotone_lower_bound 45 _).trans_eq hU.symm)
    have w_of_EE_identity := nat_poly_bound_growth_bound_predicates (y := Y) (e := 1) prob_ind_bounds homogeneous_valuation_norm_bounds (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) prob_ind_bounds)
    obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := main_nilpotency_result g M nine_implies_seven_good_params r 𝔲 D R nilpotent_vector_in_span p' m _ _ (bounded_pred_scaled H.h0 (U := U)
      ((dg.map σ).of_exists_and_bound le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (height_automorphism_invariant H.h0 σ _).trans_le ((hb i).trans w)) (by positivity) (by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact scaled_composite_construction (approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum tower_one_lower_bound (Le.mono (j := 1) (Le.mul (Le.le_of_le_R nilpotent_vector_in_span.2.1) (Le.le_of_le_R nilpotent_vector_in_span.2.1)))))))
    refine ⟨N, bound_iterated.trans ?_, k_leq_R_bound⟩
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (rational_num_bound prob_ind_bounds homogeneous_valuation_norm_bounds ?_) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (scaled_composite_construction le_rfl))
    generalize (U * Y) ^ U = W at w_of_EE_identity ⊢
    have w_of_WEx_identity : W ≤ U * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right double_submodule_via_product (show 0 ≤ U * W by linarith)]
  have ch : ∀ ξ ∈ height_bounds_and_theta_series_approximation.compatible_data k (scaling_factor_existence (D.θ p)), ∃ p', scaling_factor_existence (D.θ p') = ξ ∧ D.good_dim (D.closure_transfer_across_spans p') = D.good_dim (D.closure_transfer_across_spans p) ∧
      p' ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a ∧ ¬ D.level_relation (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) p' ∧
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.bound_predicate (D.closure_transfer_across_spans p') N := by
    rintro _ ⟨σ, x, rfl⟩
    have s2 : σ (epsilon_M M) = epsilon_M M := x _ (matrix_left_inverse (.inr ()))
    obtain ⟨p', c, -⟩ := al.1.p_adic_main_theorem σ s2 p hp.1
    obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := galois_equivariance_of_nonvanishing H.G al h𝒢 (fun i => x _ (matrix_left_inverse (.inl i))) s2 c hp excluded_index
    exact ⟨p', commutator_prop_imp, delta_x_expansion_sum, delta_eq_difference, h_main_implication, cast_to_complex σ p' delta_eq_difference.1 commutator_prop_imp⟩
  choose! f f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi bracket_c_a_zero using ch
  have c0 : 0 < E 1 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (prob_ind_bounds.E 1)) (lt_of_lt_of_le (by norm_num) prob_ind_bounds)
  have c1 : 2 * (E 1 U * U) ≤ E 2 U :=
    approximation_growth_bounds.approximate_function prob_ind_bounds (Le.mono (j := 2) (Le.mul Le.rational_num_bound (Le.mul (Le.le_of_le_R le_rfl) (Le.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 U)))))
  have y0_in_domain_X : 1 ≤ Y ^ (E 1 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ E 30 (E 2 U) * (⌊Y ^ (E 1 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 1 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := auxiliary_result_J g M nine_implies_seven_good_params r 𝔲 D _ (differential_operator_bound_monotone nilpotent_vector_in_span (approximation_growth_bounds.le_R_implies_le_E 2 dense_approximation_module_transfer)) 0 0 _ _ (Nat.zero_le _) (Nat.zero_le _) (by omega) c1
      (good_set_preservation _ _ h𝒢 (approximation_growth_bounds.le_R_implies_le_E 2 dense_approximation_module_transfer) (a := a) (K := ⊤) fun _ => trivial) 0 ⟨isSymm_zero, Subsingleton.elim (α := triplet_structure 0) _ _,
        (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ (D.good_dim (D.closure_transfer_across_spans p))
      ⌊Y ^ (E 1 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := bracket_c_a_zero ξ x
        exact ⟨l_fixes_vector_c ξ x, f2 ξ x, extend_v_to_sum_type H.G H.l D (l_fixes_vector_c ξ x).1 k_leq_R_bound (Nat.le_floor bound_iterated)⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨index_map_2, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((conj_implies_same_norm e).symm.trans
          (f1 index_map_2 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x index_map_2 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 index_map_2 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact bracket_mul_vec_commute_phi ξ (fin.mem_toFinset.1 x) j
  have unique_solution_bound := solve c0 h_self_of_nhds (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key algebra_tower_analytic_eval
  obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := cast_to_complex (RingEquiv.refl ℂ) p hp.1 rfl
  have e_at_33 := prob_ind_bounds.E 33
  have c2 : ((E 30 (E 2 U) : ℕ) : ℝ) * U ≤ E 33 U := by
    rw [approximation_growth_bounds.E_add_cancel]
    exact_mod_cast approximation_growth_bounds.approximate_function prob_ind_bounds (Le.mono (j := 1) (Le.mul (Le.le_of_le_R le_rfl) (Le.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 32 U))))
  have abs_le_one_cases : Y ≤ (E 33 U * (d + t + 2)) ^ 2 := (algebra_tower_analytic_eval.trans (mul_le_mul_of_nonneg_right unique_solution_bound (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (iterated_bound_simplification e_at_33 span_of_pair ?_).trans (pow_le_pow_right₀ (by linarith) ?_), k_leq_R_bound⟩
  · refine ((bound_iterated.trans (pow_le_pow_left₀ (by linarith) abs_le_one_cases _)).trans ((pow_mul _ _ _).ge.trans
      (nat_poly_bound_growth_bound_predicates e_at_33 span_of_pair (by positivity) le_rfl (approximation_growth_bounds.up c1)))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) e_at_33)
  · simp only [hU, approximation_growth_bounds.E_add_cancel]
    exact approximation_growth_bounds.E_mono_left (by omega) R

end good_triples_height.P
