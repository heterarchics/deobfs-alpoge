import Proofs.box_lemma_construction

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.function_class_and_bijections
open good_triples_height good_triples_height.C matrix_quadratic_form_bounds approximation_growth_bounds approximation_growth_bounds.P approximation_growth_bounds.analysis_matrix_tools Matrix Complex Filter Topology Finset
open good_triples_height.C.adjoin_generation_property hiding j_invariant_like theta_ratio_finset
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
open zero_count_main (bracket_structure theta_function_properties_trace_identities_and_valuation_bounds list_is_alpha_good)
variable {g : ℕ}

def Box (τ : triplet_structure g) (z : congruent_mod_n g) (w : ℂ) : Prop := ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
  (fun i => (z i).im) = τ.map im *ᵥ α ∧ (∀ i, |(z i).re| ≤ 2 * (g + 2) ^ 2) ∧ |w.re| ≤ 2 * (2 * (g + 2) ^ 2)

theorem j_invariant_like (complement_mul_mu : strong_lift_property) {τ : triplet_structure g} (h : good_symmetric_matrix τ) {z : congruent_mod_n g} {w : ℂ} (pair_set_bounded_dependence_structure : Box τ z w) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(τ i j).im| + 1 - w.im / K ^ 2 ≤ l) : good_symmetric_matrix (sym (p_lifts_to_ring (restrict_upper τ) ((K : ℂ)⁻¹ • z) (w / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := pair_set_bounded_dependence_structure
  have witt_trunc_lift : sym (restrict_upper τ) = τ := sym_is_symm_inv h.1
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (complement_mul_mu g _ _ _ (K⁻¹ • α)).2 (witt_trunc_lift.symm ▸ h) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [witt_trunc_lift, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [tail_2, witt_trunc_lift]
    linarith

theorem theta_ratio_finset {M R b : ℕ} (h_mu_property : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds (g + 1) M b) (hb : b ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ R * R + 1) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      o * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + o ≤ E 4 R := by
  have hR : growth_param_conditions R := h_mu_property.tower_one_lower_bound.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ iterated_power_tower_bounded_height_finiteness 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (iterated_op_monotone (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans h_mu_property.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_mu_property.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.le_of_le_R le_rfl
  have g1 : Le 0 R (g + 1) := Le.le_of_le_R (h_mu_property.g_le_b.trans hb)
  have one_le_I_one : Le 2 R o := (Le.add ((a 0).mul (a 0)) Le.rational_num_bound : Le 2 R (R * R + 1)).Le_antitone ho
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.le_of_le_R (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.rational_num_bound) (Le.le_of_le_R m)) Le.rational_num_bound : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).Le_antitone hn
  exact ⟨by omega, up (le_one_of_le_enum hR (Le.mul Le.rational_num_bound ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (le_one_of_le_enum hR (((one_le_I_one.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (one_le_I_one.mono (k := 6))).mono)⟩

theorem gen (weighted_step_sum : analytic_framework_hypotheses) (analytic_framework_implies_fourier_decomposition : fourier_decomposition_existence) (twisted_eval_hom : p_henselian_separation_property) (adj : list_extension_degree_bound) (h_degree_bound_3 : degree_bound_closure_properties_approximation_growth_bounds) (main_parametrization_existence_analytic_parametrization_3 : main_parametrization_existence_analytic_parametrization_2) (complement_mul_mu : strong_lift_property) (nz : nonvanishing_on_set_homogeneous_polynomial_nonvanishing) (main_construction_result_analytic_quotient_approximant_construction : analytic_quotient_approximant_construction) (norm_bound_via_real_span : heat_kernel_expansion)
    (lim : parametric_extension_lemma) {M b R : ℕ} (h_mu_property : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds (g + 1) M b) (hb : b ≤ R) {I N : Type} [Fintype I] [DecidableEq I] [Fintype N]
    (nat_seq_to_real_seq : Fintype.card I ≤ 9 * (R * R)) (cN : Fintype.card N ≤ R * R + 1) (y2 : list_is_alpha_good 4 (inverse_norm_list I)) {τ : (I → ℝ) → triplet_structure g}
    {Z : N × Bool → (I → ℝ) → congruent_mod_n g} {U : N × Bool → complex_valued_function I} (def_delta_weighted_term : ∀ i j, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => τ x i j)
    (four_vector_interleave : ∀ k i, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => Z k x i) (W_cubed_zero : ∀ k, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => U k x) (h_self_of_nhds_2 : ∀ x, good_symmetric_matrix (τ x))
    (pair_set_bounded_dependence_structure : ∀ k x, Box (τ x) (Z k x) (U k x)) (z0 : ∀ o x, Z (o, false) x = 0) (cone_u_mem : ∀ o x, U (o, true) x = 0) (p0 : N)
    (u0 : ∀ x, U (p0, false) x = 0) : ∃ L₂, (∀ u ∈ inverse_norm_list I, u ∈ L₂) ∧ list_is_alpha_good (E 4 R) L₂ ∧ bounded_degree_property_approximation_growth_bounds L₂ 14 (E 4 R) ∧ (∀ x, restrict_upper (τ x) ∈ divisibility_structure g) ∧
      (∀ o a, re_im_in_power_of_W L₂ 1 fun x => monomial_to_poly M a (restrict_upper (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x)) ∧
        ∀ o, re_im_in_power_of_W L₂ 1 fun x => ex (U (o, false) x / 2) := by
  classical
  have hM1 : auxiliary_structure_hypotheses_transcendence_flatness_framework (g + 1) M := ⟨h_mu_property.low, dvd_trans ⟨16, rfl⟩ h_mu_property.dvd⟩
  have hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M := ⟨(mono_right_2 3 (by omega)).trans h_mu_property.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties, implies_conjunction_of_properties, roundtrip⟩ := main_parametrization_existence_analytic_parametrization_3.2 _ M b h_mu_property
  obtain ⟨ν, _, den, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := main_construction_result_analytic_quotient_approximant_construction g M hM
  have cs : ∀ n, Fintype.card (finset_inr_univ n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, shift_two, degree_triple⟩ := theta_ratio_finset h_mu_property hb delta_x_expansion_sum cN
  have pair_relation_def : 65536 ≤ R := h_mu_property.tower_one_lower_bound.mono hb
  have seq_E6_toM : g + 1 ≤ R := h_mu_property.g_le_b.trans hb
  have transfer_relation_at_N : M ≤ R := h_mu_property.le.1.trans hb
  have is_real_vector : 65536 * R ≤ R * R := Nat.mul_le_mul_right R pair_relation_def
  have g_inverse_lipschitz : E 3 b ≤ E 4 R := up (E_monotone 3 hb)
  have eventually_property_c_at_top : E 4 b ≤ E 4 R := E_monotone 4 hb
  generalize E 4 R = B at shift_two degree_triple g_inverse_lipschitz eventually_property_c_at_top ⊢
  choose Φ cf hΦ using norm_bound_via_real_span g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have witt_trunc_lift : ∀ x, sym (restrict_upper (τ x)) = τ x := fun x => sym_is_symm_inv (h_self_of_nhds_2 x).1
  have gamma_existence_2 : ∀ x, restrict_upper (τ x) ∈ divisibility_structure g := fun x => main_parametrization_existence_analytic_parametrization_3.1 _ _ ((witt_trunc_lift x).symm ▸ h_self_of_nhds_2 x)
  have integrated_counting_function : ∀ k x, (restrict_upper (τ x), (2 * Real.pi * Complex.I) • Z k x) ∈ nonvanishing_evaluation_set g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := pair_set_bounded_dependence_structure k x; ⟨gamma_existence_2 x, nz g M hM _ (gamma_existence_2 x) _ α a1 ((witt_trunc_lift x).symm ▸ a2)⟩
  have w_of_EE_identity : ∀ p, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => restrict_upper (τ x) p := fun p => def_delta_weighted_term _ _
  have w_of_WEx_identity : ∀ (z : ℂ) k i, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => (z • Z k x) i := fun z k i => scalar_mult_of_bounded_function z (four_vector_interleave k i)
  have W_Ex_zero_if_EE_eigen : ∀ k, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => U k x / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using scalar_mult_of_bounded_function ((K : ℂ) ^ 2)⁻¹ (W_cubed_zero k)
  have pc := fun k a => chain_rule_derivative_formula (fun p => (relation_decomposition_with_shift h_degree_bound_3 (w_of_EE_identity p) y2).1) (fun i => (relation_decomposition_with_shift h_degree_bound_3 (w_of_WEx_identity _ k i) y2).1)
    fun x => (h_main_implication a).1 _ (integrated_counting_function k x)
  have perm_cond_apply := fun k => exponential_half_derivative (relation_decomposition_with_shift h_degree_bound_3 (W_cubed_zero k) y2).1
  have hs := fun x k l h => member_implies_in_span weighted_step_sum (main_parametrization_existence_analytic_parametrization_3.1 _ _ (j_invariant_like complement_mul_mu (h_self_of_nhds_2 x) (pair_set_bounded_dependence_structure k x) (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (h_degree_bound_3 I (inverse_norm_list I) 0 0 0 0).2.2.2.2 _ fun (a : (N × Bool) × monic_weighted_homogeneous_structure g M) x =>
    ex (U a.1 x / 2) * monomial_to_poly M a.2 (restrict_upper (τ x), (2 * Real.pi * Complex.I) • Z a.1 x)
  have s1 : ∀ a : (N × Bool) × monic_weighted_homogeneous_structure g M, smooth_complex_function fun x =>
      ex (U a.1 x / 2) * monomial_to_poly M a.2 (restrict_upper (τ x), (2 * Real.pi * Complex.I) • Z a.1 x) :=
    fun a k => ((perm_cond_apply a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have matrix_right_inverse := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => p_lifts_to_ring (restrict_upper (τ x)) ((K : ℂ)⁻¹ • Z k x) (U k x / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * monomial_to_poly M d (v, 0)) _
    (fun a p => Φ a.2 (p_lifts_to_ring (restrict_upper (τ p.1)) ((K : ℂ)⁻¹ • Z a.1 p.1) (U a.1 p.1 / K ^ 2), p.2))
    (by omega) (property_monotone_in_cardinality t2 g_inverse_lipschitz) sum_bounded_by_next_growth (by omega) (by
      simp only [Fintype.card_prod, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul seq_E6_toM seq_E6_toM); omega) t1 (fun p => degree_monotonicity_analysis_matrix_tools (implies_conjunction_of_properties p) g_inverse_lipschitz) (fun t => (opaque_implication_3 t).2)
    (fun q k p => degree_monotonicity_analysis_matrix_tools (property_preservation_under_map_bounded_polynomial_box_construction complement_mul_mu w_of_EE_identity (w_of_WEx_identity _ k) (sum_of_bounded_functions (W_Ex_zero_if_EE_eigen k) (constant_function_is_bounded_analysis_matrix_tools _ _)) p) (by omega))
    (fun q a => ⟨scalar_mult_of_bounded_function _ (finite_sum_of_bounded_functions _ fun d => scalar_mult_of_bounded_function _ (degree_monotonicity_analysis_matrix_tools (roundtrip d) eventually_property_c_at_top)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (differentiability_of_evaluation weighted_step_sum twisted_eval_hom hM1 d (opaque_implication_3 t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, double_submodule_via_product⟩ := (hΦ a.2 _ _ _).1 (gamma_existence_2 x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (relation_decomposition_with_shift h_degree_bound_3 (property_preservation_under_map_bounded_polynomial_box_construction complement_mul_mu w_of_EE_identity (w_of_WEx_identity _ a.1) (W_Ex_zero_if_EE_eigen a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, double_submodule_via_product.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(τ x i j).im| + 1 - (U k x).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((relation_decomposition_with_shift h_degree_bound_3 (def_delta_weighted_term _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((relation_decomposition_with_shift h_degree_bound_3 (W_cubed_zero k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨implies_four_properties _ (j_invariant_like complement_mul_mu (h_self_of_nhds_2 _) (pair_set_bounded_dependence_structure k _) hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, abs_le_one_cases, main_result_step_three⟩ := (h_degree_bound_3 I (inverse_norm_list I) B 0 0 0).2.2.2.2 (N × ((monic_weighted_homogeneous_structure g M ⊕ monic_weighted_homogeneous_structure g M) ⊕ ν) ⊕ N)
    (Sum.elim (fun a x => Sum.elim (double_poly_map M) (fun a p => (den a p)⁻¹) a.2
      (restrict_upper (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x)) fun o x => ex (U (o, false) x / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, re_im_in_power_of_W L₁ 1 fun x => double_poly_map M a (restrict_upper (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x) := by
    rintro o (a | a)
    · simpa only [z0, u0, smul_zero, x0, one_mul, double_poly_map,
        Sum.elim_inl] using a3 ((p0, false), a)
    · simpa only [cone_u_mem, x0, one_mul, double_poly_map, Sum.elim_inr] using a3 ((o, true), a)
  have matrix_left_inverse := extension_increases_bound adj (by omega) matrix_right_inverse (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using degree_triple)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (perm_cond_apply _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, degree_monotonicity_analysis_matrix_tools (m1 o a) (by omega), constant_function_is_bounded_analysis_matrix_tools _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, two_pow_le_ack_three⟩ := delta_eq_difference a
        exact ⟨_, _, constant_function_is_bounded_analysis_matrix_tools _ 1, degree_monotonicity_analysis_matrix_tools ((h_degree_bound_3 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (integrated_counting_function _ x)]; exact ⟨two_pow_le_ack_three _ (integrated_counting_function _ x), mul_inv_cancel₀ (two_pow_le_ack_three _ (integrated_counting_function _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := analytic_framework_implies_fourier_decomposition g M 0 0 hM.to_nat_primrec hM.iterate_R_ge_two
        refine ⟨_, _, degree_monotonicity_analysis_matrix_tools (finite_sum_of_bounded_functions univ fun d => scalar_mult_of_bounded_function (z d) (a3 ((o, false), d, none, none))) (by omega), constant_function_is_bounded_analysis_matrix_tools _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : congruent_mod_n g => basis_product none u * basis_product none u * int_weight_to_lie 0 u) = 1 := funext fun u => by simp [basis_product, int_weight_to_lie]
        simp only [z0, smul_zero, monomial_to_poly, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (const_one_is_polynomial weighted_step_sum) _ (member_implies_in_span weighted_step_sum (gamma_existence_2 x)), Sum.elim_inr]
        rw [mul_comm, P.spec_condition_a, div_self (nonvanishing_of_opaque_evaluation twisted_eval_hom hM (gamma_existence_2 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  exact ⟨L₂, c2, (main_result_step_three (monotonicity_of_relation_in_D y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show re_im_in_power_of_W L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (double_poly_map M) (fun a p => (den a p)⁻¹) a.2)
          (restrict_upper (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x) ξ by
        obtain ⟨P, p1, p2⟩ := (h_main_implication a.2).2 ξ
        rw [funext fun x => p2 _ (integrated_counting_function (a.1, true) x)]
        exact (h_degree_bound_3 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => abs_le_one_cases (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact degree_monotonicity_analysis_matrix_tools (sum_of_bounded_functions (finite_sum_of_bounded_functions _ fun p => product_of_bounded_functions_analysis_matrix_tools (lattice_extension c2 ((relation_decomposition_with_shift h_degree_bound_3 (w_of_EE_identity p) y2).2 j)) (d _))
        (finite_sum_of_bounded_functions _ fun i => product_of_bounded_functions_analysis_matrix_tools (lattice_extension c2 ((relation_decomposition_with_shift h_degree_bound_3 (w_of_WEx_identity _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(perm_cond_apply _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (perm_cond_apply (o, false)).2 j]
      exact degree_monotonicity_analysis_matrix_tools (scalar_mult_of_bounded_function _ (product_of_bounded_functions_analysis_matrix_tools (abs_le_one_cases (.inr o)) (lattice_extension c2 ((relation_decomposition_with_shift h_degree_bound_3 (W_cubed_zero _) y2).2 j)))) (by omega))), matrix_left_inverse, gamma_existence_2,
    fun o a => abs_le_one_cases (.inl (o, .inl (.inr a))), fun o => abs_le_one_cases (.inr o)⟩

end diophantine_approximation_bounds_7.function_class_and_bijections
