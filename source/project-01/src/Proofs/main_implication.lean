import Proofs.sqrt_ratio_inequalities

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences

theorem main_prop_implication_chain : prop_a_implies_b_c_e := by
  intro trivial_opaque_structure_instance prop_a_implies_b_chain prop_a_implies_bc A d n S b C J t Q pre
  have nonzero_derivation_exists : implication_chain_framework.nonempty_solution_with_pi_bound_implication_chain_framework := by
    have h := trivial_opaque_structure_instance.fib; unfold implication_chain_framework.prop_reduced_hypothesis_set at h; casesm* _ ∧ _; assumption
  have solution_element_property_implies_height_degree_control : implication_chain_framework.implication_chains_a_b := by
    have h := trivial_opaque_structure_instance.fib; unfold implication_chain_framework.prop_reduced_hypothesis_set at h; casesm* _ ∧ _; assumption
  have from_hypotheses_scaled_distance_bounds : implication_chain_framework.scaled_distance_bounds := by
    have h := trivial_opaque_structure_instance.fib; unfold implication_chain_framework.prop_reduced_hypothesis_set at h; casesm* _ ∧ _; assumption
  have approximation_monotone_increasing_holds : approximation_monotone_increasing := by
    have h := trivial_opaque_structure_instance.rep; unfold master_conjunction_of_all_properties_sieve_approximation_implications at h; casesm* _ ∧ _; assumption
  have opaque_instance : nonneg_scalar_invariance := by
    have h := trivial_opaque_structure_instance.rep; unfold master_conjunction_of_all_properties_sieve_approximation_implications at h; casesm* _ ∧ _; assumption
  have smooth_number_monotone_smooth_number_sieve_bounds : smooth_number_monotone_approximation_framework := by
    have h := trivial_opaque_structure_instance.construct_triple_from_structure; unfold all_hypotheses_conjunction_approximation_framework at h; casesm* _ ∧ _; assumption
  have smooth_number_log_bound_proof : smooth_number_log_bound := by
    have h := trivial_opaque_structure_instance.construct_triple_from_structure; unfold all_hypotheses_conjunction_approximation_framework at h; casesm* _ ∧ _; assumption
  have h_growth_control : implication_chain_framework.prop_polynomial_growth_control := trivial_opaque_structure_instance.main_result_e
  have hpb := prop_a_implies_b_chain S b C J t Q pre
  have intro_hypothesis_13 := prop_a_implies_bc S b C J t Q pre
  intro σ _ _ Z z α γ a y hc
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.q_lower_bound
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by linarith
  have galois_descent_main_group_action_analytic_chart_data : 4000 ≤ t := hpb.1
  have flat_subproperty_from_valuation_separation : 1 ≤ t := by linarith
  have hJ1 : 1 ≤ J := by linarith [pre.sigma_tendsto_at_top.U36_one_plus_U_bound]
  have is_homogeneous_5 : t ^ b ≤ (S.lam : ℝ) := by rw [pre.num.lam]; exact Nat.le_ceil _
  have h_power_bound_5 : 8 * (Q : ℝ) ^ 60 ≤ t :=
    calc 8 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
      _ ≤ t := pre.t_lower_bound
  have product_valuation_bound_relation_valuation_construction : t ≤ t ^ b := le_self_pow₀ flat_subproperty_from_valuation_separation (by have := pre.sigma_tendsto_at_top.b_lower_bound; omega)
  have theorem_implies : ((Q ^ 122 : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)).trans pre.t_lower_bound
  have from_membership : (1 : ℝ) ≤ ((Q ^ 122 : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ h_q_plus_one_bound
  have hρ : ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have positive_definite_lattice_reduction_holds : (extended_object S b J t Q).scaled_lambda 60 = (S.lam : ℝ) / (Q : ℝ) ^ 60 := rfl
  have v_le_bound_expr : 2 + √(12 * ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) + 8) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 :=
    sqrt_bound_ratio pre.sigma_tendsto_at_top.b_lower_bound (one_le_pow₀ h_q_plus_one_bound) h_power_bound_5 is_homogeneous_5 hρ (Nat.cast_nonneg _)
  have h_lambda_bound : 1 + (S.lam : ℝ) * √((n : ℝ) / ((Q ^ 122 : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    refine sqrt_ratio_bound_main_implication_chain_2 (by positivity) (by linarith) (Nat.cast_nonneg _) ?_ (by linarith)
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.pair_n_le_m_plus_one
    have e1 : (((Q : ℝ) ^ 60) ^ 2) = (Q : ℝ) ^ 120 := by rw [← pow_mul]
    have e2 : ((Q ^ 122 : ℕ) : ℝ) = (Q : ℝ) ^ 120 * (Q * Q) := by push_cast; ring
    rw [e1, e2]
    have h0 : 0 ≤ (Q : ℝ) ^ 120 := by positivity
    generalize (Q : ℝ) ^ 120 = X at h0 ⊢
    have : (n : ℝ) * 4 ≤ Q * Q := by nlinarith
    nlinarith

  have hy : A.finite_step_range_condition y := hc.germ_rep.1.1
  let N : Fin (Q ^ 122) → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have n_negative : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_injective_26 : Function.Injective N := fun v w hvw => by
    simp only [N] at hvw; exact Fin.ext (by omega)
  have h_factorial_bound : ∀ v, |N v| ≤ ((Q ^ 122 : ℕ) : ℤ) := fun v => by
    have := v.isLt
    simp only [N]; rw [abs_le]; constructor <;> omega
  have one_le_h : 1 ≤ Q ^ 122 := Nat.one_le_pow _ _ (by have := pre.q_lower_bound; omega)
  obtain ⟨F⟩ := nonzero_derivation_exists Z z α γ y ⌊t ^ (b + 16)⌋₊ (Q ^ 122) (Q ^ 122) N 0 hc.indexed_family_indep hc.ne h_injective_26 h_factorial_bound one_le_h hy hc.card_is_finite.1
  have h_theta_param : ∀ u : ℕ, F.density_condition_good_points_density ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by have := n_negative v; simp only [mul_one]; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hc.sum.trans (((pow_le_pow_right₀ h_q_plus_one_bound (by norm_num : 28 ≤ 200)).trans pre.t_lower_bound).trans
      (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)))
  have k_j_bound : 0 < Q ^ 122 ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 9 := ⟨one_le_h, theorem_implies.trans (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))⟩
  have h_pow_le_t : ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 10 := theorem_implies.trans (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    h_growth_control F S b C J t a _ _ _ ((u : ℤ), 1) pre.num pre.sigma_tendsto_at_top pre.n_positive hc.ne hc.indexed_family_indep.1 hy hc.germ_rep.2 hsum hc.interleave_sequences_arithmetical_definability k_j_bound
      h_pow_le_t hρ hc.card_is_finite.2 (h_theta_param u) (ht_bound_by_J_pow_three_halves hJ1 hu)
  have hπ' : 2 * 0 + 2 * ((Q ^ 122 : ℕ) : ℝ) * Real.exp (z γ - z α) ≤ 2 * J ^ (-1 / 2 : ℝ) := by
    have hx : z γ - z α ≤ -t ^ 2 := by
      have := hc.distance_p1X_2L; change z γ + t ^ 2 ≤ z α at this; linarith
    have := exp_decay_bound_main_implication_chain_2 galois_descent_main_group_action_analytic_chart_data hJ1 hpb.2.2.2.2 theorem_implies hx
    linarith
  refine ⟨fun u => F.ef ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  ·
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have hff := solution_element_property_implies_height_degree_control F S ((u : ℤ), 1) hy (h_theta_param u)
    refine ⟨⟨hff.1, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono hff.2.1 (le_trans intro_hypothesis_13.nodes.2.1 (Nat.le_mul_of_pos_left _ (by norm_num))), ?_⟩, ?_⟩
    · change d.D _ ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · have h1 := opaque_instance S _ a _ _ _ _ ((Q ^ 122 : ℕ) : ℝ≥0) hrep
      rw [smul_inv_smul₀ (by positivity)] at h1
      refine approximation_monotone_increasing_holds S _ _ _ _ _ _ _ _ _ h1 ?_ ?_ ?_
      · rw [NNReal.coe_natCast, positive_definite_lattice_reduction_holds]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · change ((98 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) - _
        simp only [Nat.cast_ofNat]; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        have : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        push_cast; linarith

  ·
    obtain ⟨τ₀, g_nonzero_tau, distance_bound_2, fin_d_bound⟩ := from_hypotheses_scaled_distance_bounds F S hy
      (le_trans (by have := pre.q_lower_bound; omega) (Nat.le_self_pow (by norm_num) Q)) n_negative
    have h_sum_bound_12 : F.step_integral S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simp [Real.exp_nonneg])).1
    have h_ae_nonsingular := smooth_number_log_bound_proof S τ₀ (J ^ (3 / 2 : ℝ)) 1 g_nonzero_tau one_pos fun s => (distance_bound_2 s).trans h_sum_bound_12
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ J ^ 6 := by
      rw [div_one]
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 := le_trans (by linarith [pre.sigma_tendsto_at_top.U36_one_plus_U_bound]) (le_self_pow₀ hJ1 (by norm_num))
      have e : J ^ 6 = J ^ 2 * J ^ 4 := by ring
      nlinarith [sq_nonneg J]
    have hX : hermitian_norm (F.ef (0, 1)).shift_by_neg_mean ≤ ((Q ^ 122 * ⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) :=
      eisenstein_lattice_construction.projective_height_bound (solution_element_property_implies_height_degree_control F S (0, 1) hy (h_theta_param 0)).2.1
    rw [Nat.cast_mul] at hX
    have four_k_eq : hermitian_norm (F.ef (0, 1)).shift_by_neg_mean / ((Q ^ 122 : ℕ) : ℝ) ≤ ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith [mul_comm ((Q ^ 122 : ℕ) : ℝ) ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ)]
    refine smooth_number_monotone_smooth_number_sieve_bounds S _ _ _ _ h_ae_nonsingular hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [normed_smul_metric_space.zero_smul']
    · have ratio_le_sum_cross : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        haveI := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := fin_d_bound q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [ratio_le_sum_cross, NNReal.coe_natCast] at hs
      refine hs.trans ?_
      rw [positive_definite_lattice_reduction_holds]
      exact sqrt_expression_bound_main_implication_chain_2 (Nat.one_le_cast.2 hm) from_membership four_k_eq (Nat.cast_nonneg _) (g_nonzero_tau q) hq v_le_bound_expr

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
