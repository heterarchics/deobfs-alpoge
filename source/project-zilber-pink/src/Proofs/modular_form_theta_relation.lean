import Proofs.cell_dimension_bounds
import Proofs.approximation_data_algebra
import Proofs.bordered_det_interpolation

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main.divisibility_modular_approximation
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial fast_growing_bounds_algebraic.K
variable {D : data_bundle_almost_complex_lattice_automorphic} {R a b k r r' M M' : ℕ} {F : ℕ → ℕ}

theorem divisibility_upward_closed_divisibility_modular_approximation {c : galois_descent_framework.matrix_inverse_data D} (h : analytic_diophantine_approximation.bounded_chart_structure D c a) (l : a ≤ b) : analytic_diophantine_approximation.bounded_chart_structure D c b :=
  have l' : (a : ℝ) ≤ b := Nat.cast_le.2 l
  ⟨⟨h.sz.1.trans l', fun i p => (h.sz.2 i p).imp (·.trans l') (·.trans l')⟩, fun y u => ⟨(h.reindex_family_via_equiv_structure_transfer_via_reindexing y u).1.trans l', fun v w => (h.reindex_family_via_equiv_structure_transfer_via_reindexing y u).2 v
    (Metric.closedBall_subset_closedBall (inv_anti₀ (diophantine_approximation_and_covering.tower_positive_diophantine_approximation_and_covering (b := a) (y := y)) (diophantine_approximation_and_covering.tower_monotone_in_base_diophantine_approximation_and_covering l)) w)⟩,
    let ⟨e, Ψ, p, q, s, t, u⟩ := h.mid; ⟨e, Ψ, p, q, s, t, fun i j => (u i j).imp (·.trans l') (·.trans l')⟩⟩
theorem wt {η : vec_2 D.n ℝ → Fin r → ℂ} (h : galois_descent_framework.cartan_matrix_condition M k η) : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M η k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨_, p, q⟩ =>
  smoothness_elimination_density.K.bounded_fn_congr (smoothness_elimination_density.K.bounded_fn_weighted_homogeneous_eval (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) p) q⟩⟩
theorem reflexivity (D : data_bundle_almost_complex_lattice_automorphic) : compatible_embedding_structure D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.minimal_sub_object 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [map_to_real_x, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem theta_map_relation {S : zeta_measure_structure} (nm : uniform_filtration_lift_structure F S) (h : bounded_integral_element_bounded_integrality D R) (l : OpSubgroupStructure M R) (l' : OpSubgroupStructure M' R) : complex_invariance (F R) (pair_in_scaled_fiber_product D.X ((S.C D).θ M) ((S.C D).θ M')) := by
  have bad_reduction_condition : 1 ≤ R := l.1.trans_le l.2.2
  have d := nm.to_onnf_abbrev D D 1 0 M M' R h h l l' (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [by simpa using tower_exp_and_integral_bounds.alpha_k_is_integer (K := ℚ) (c := 1) (by simpa using bad_reduction_condition) bad_reduction_condition, tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds bad_reduction_condition]) (fun _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds bad_reduction_condition) (reflexivity D)
  simpa only [map_to_real_x, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem relation_preserved_under_append (B : growth_param_conditions R) {T : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (h : complex_invariance a T) (l : a ≤ R) (u : r ≤ R) (u' : r' ≤ R) :
    complex_invariance (A 9 R) (· ∈ {p : Fin (r + r') → ℂ | ∃ x x', T (x, x') ∧ p = Fin.append x x'}) := by
  have : sc_reaches_class (sc_from_ack_two B) a 0 := ⟨l⟩
  have : sc_reaches_class (sc_from_ack_two B) r 0 := ⟨u⟩
  have : sc_reaches_class (sc_from_ack_two B) r' 0 := ⟨u'⟩
  have d := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two B) h).comp (Fin (r + r') → ℂ) (fun p => (p ∘ Fin.castAdd r', p ∘ Fin.natAdd r)) _
  refine ((d.up (j := 9)).congr_pred fun _ p => ⟨?_, fun t => ⟨_, _, t, Fin.append_castAdd_natAdd.symm⟩⟩).h
  rintro ⟨x, x', t, rfl⟩
  exact (congrArg T (Prod.ext (_root_.funext (Fin.append_left x x')) (_root_.funext (Fin.append_right x x')))).mpr t

theorem theorem_exists_approximation (F : ℕ → ℕ) (S : zeta_measure_structure) : decomposition_implies_main_goals F S := fun zp drop_prefix_x g nm wr ge gamma_existence_2 nu weight_div_mul_left b_jacobi_identity lo D M R h iterated_schwartz_lemma_alg_closed => by
  obtain ⟨-, c, hB, rho_commutes_with_smul⟩ := ge D R _ h le_rfl
  have m_divisible_by_three : ∀ x, growth_param_conditions x → OpSubgroupStructure 3 x := fun x u => ⟨by decide, dvd_rfl, le_trans (by decide) u⟩
  have degree_triple := nm.nm D 3 R h (m_divisible_by_three R h.1)
  have valuation_of_prime_power_times_element := nm.nm D M R h iterated_schwartz_lemma_alg_closed
  obtain ⟨k, matrix_right_inverse, bs⟩ := degree_triple.bs
  have r1 := J.infl_le_one_step g R
  have r2 := J.infl_le_one_step g (F R)
  have h1 := diophantine_approximation_and_covering.monotone_in_rank_bound h r1
  have B := (diophantine_approximation_and_covering.monotone_in_rank_bound h1 r2).1
  obtain ⟨t, Q, -, hQ⟩ := wr D 3 _ h1 (m_divisible_by_three _ h1.1) c.tochart_data_structure k matrix_right_inverse bs
  have embed_to_r_vector : ∀ J, ∀ x, F (F R) ≤ x → analytic_path_structure x (Q J) := fun J x u => ⟨((hQ J).1.totalDegree_le.trans ((gl_scaling_invariance.ad h1.1 (gl_scaling_invariance.filter_mul_step h1.1 (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer matrix_right_inverse) (gl_scaling_invariance.ad h1.1
    (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ((cell_dimension_bound c.tochart_data_structure).trans h1.2.1.1)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements h1.1 (by decide)))) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements h1.1 (by decide))).trans (g.le _))).trans u,
    fun m => tower_exp_and_integral_bounds.denominator_monotone ((hQ J).2.1 m) u⟩
  have t1 := drop_prefix_x D _ c.tochart_data_structure _ _ k t Q h1.1 r2 (degree_triple.r.trans r2) (matrix_right_inverse.trans r2) rho_commutes_with_smul.sz.1 hB degree_triple.sc (b_jacobi_identity D _ _ h1 le_rfl) (lo D _ _ h1 le_rfl)
    fun J => ⟨embed_to_r_vector J _ le_rfl, (hQ J).2.2 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V⟩
  obtain ⟨ζ, N, z, triangular_action_conditions, height_bound_implications, map_int_to_rat, pt⟩ := zp _ (gl_scaling_invariance.tower_one_lower_bound (j := 9) B)
  have pa := pt _ _ (relation_preserved_under_append B (theta_map_relation nm h (m_divisible_by_three R h.1) iterated_schwartz_lemma_alg_closed) r2 (degree_triple.r.trans r2) (valuation_of_prime_power_times_element.r.trans r2))
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at z height_bound_implications map_int_to_rat pa
  have L : A 12 (F (F R)) ≤ iterate_99 F R := diophantine_approximation_and_covering.A_9i_le_iterated_F g R (i := 2) (k := 99)
  have minimum_exponential_sum_implies_zero_derivative : F R ≤ A 12 (F (F R)) := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r2
  have block_extract_lower_right := diophantine_approximation_and_covering.monotone_in_rank_bound h1 minimum_exponential_sum_implies_zero_derivative
  have n0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  refine ⟨c, ζ, tower_exp_and_integral_bounds.denominator_monotone z ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)).trans L), _, L, ⟨block_extract_lower_right.1, block_extract_lower_right.2.1, ⟨iterated_schwartz_lemma_alg_closed.1, iterated_schwartz_lemma_alg_closed.2.1, iterated_schwartz_lemma_alg_closed.2.2.trans (r1.trans minimum_exponential_sum_implies_zero_derivative)⟩, degree_triple.r.trans minimum_exponential_sum_implies_zero_derivative,
    valuation_of_prime_power_times_element.r.trans minimum_exponential_sum_implies_zero_derivative, divisibility_upward_closed_divisibility_modular_approximation rho_commutes_with_smul minimum_exponential_sum_implies_zero_derivative⟩, ⟨k, matrix_right_inverse.trans minimum_exponential_sum_implies_zero_derivative, wt bs, t / N, fun J => (N : ℂ) • Q J, t1.trans ?_, fun J =>
      ⟨(homogeneousSubmodule _ ℂ _).smul_mem _ (hQ J).1, approx_le_mono_zeta (map_int_to_rat _ _ (embed_to_r_vector J _ (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)), fun y u => ?_⟩⟩,
    ⟨nu D R _ h minimum_exponential_sum_implies_zero_derivative, weight_div_mul_left D R _ h minimum_exponential_sum_implies_zero_derivative⟩, fun γ u => ?_, pa⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (j := 6) (by decide)) height_bound_implications)) (norm_nonneg _))
    rw [norm_div, Complex.norm_natCast, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 triangular_action_conditions.ne')]
  · rw [(hQ J).2.2 y u, smul_eval, ← mul_assoc, div_mul_cancel₀ _ n0]
  · obtain ⟨x, p, -, q⟩ := ((gamma_existence_2 D R h).2.2 M iterated_schwartz_lemma_alg_closed.1 iterated_schwartz_lemma_alg_closed.2.2).2 γ ((show D.tag_of 3 ≤ D.tag_of 1 from
      Subgroup.closure_mono fun _ v => And.intro v.1 fun _ _ => one_dvd _) u)
    exact ⟨x, diophantine_approximation_and_covering.integer_poly_predicate_monotone p minimum_exponential_sum_implies_zero_derivative, q⟩

end fast_growing_bounds_algebraic.approximation_data_main.divisibility_modular_approximation
