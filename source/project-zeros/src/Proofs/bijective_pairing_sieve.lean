module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.bijective_pairing_hypotheses
public import Proofs.pigeonhole_mod_lift
public import Proofs.zmod_equidistribution_projection
public import Proofs.l2_tower_comparison_bound
public import Proofs.sieve_zeta_extension
public import Proofs.free_lattice_independence
public import Proofs.surjection_measure_transfer
public import Proofs.independence_measure_action
public import Proofs.bijective_pairing_threshold
public import Proofs.galois_field_existence_2
public import Proofs.convexity_sieve_bounds
public import Proofs.box_product_count_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

private theorem eq_of_same_Y {w : main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {ξ ζ : approximation_data_field_sieve_construction w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  simp only at h
  subst h
  rfl

private theorem bijective_2 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zmod_shift_add a d := by
  refine ⟨fun a a' h => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩⟩
  · funext α
    have := congrFun h α
    simp only [zmod_shift_add] at this
    exact add_right_cancel this
  · funext α
    simp only [zmod_shift_add, sub_add_cancel]

private abbrev box_pair_partial_map {σ : Type} {q₁ q₁' q₃ : ℕ} (d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))
    (c : Box fun _ : σ => q₃) : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') :=
  (d.1, zmod_shift_add d.2 c)

private theorem box_pair_map_bijective {σ : Type} {q₁ q₁' q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') => box_pair_partial_map d c := by
  have hb := bijective_2 (Q := fun _ : σ => q₁') c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [box_pair_partial_map, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem box_pairing_bijective_bijective_pairing_existence {σ : Type} {q q₂ q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂) => box_pair_second_component_update p c := by
  have hb := bijective_2 (Q := fun _ : σ => q₂) c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [box_pair_second_component_update, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem inverse_power_decay_modular_polynomial_evaluation_bounds {T τ S : ℝ} (hT : 2 ≤ T) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ (T ^ 9)⁻¹) (hS : S ≤ T)
    (hS0 : 0 ≤ S) : additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h τ S ≤ (T ^ 2)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  unfold additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h
  have im_lower_bound_relaxation : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 6)⁻¹ := by
    have h1 : τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow g_nonzero_tau hτ (by norm_num)
    have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ ((27 : ℝ) / 4))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    have nonzero_weight_existence_main_implication_chains_2 : T ^ (6 : ℝ) = T ^ (6 : ℕ) := by exact_mod_cast Real.rpow_natCast T 6
    have h3 : (T ^ ((27 : ℝ) / 4))⁻¹ ≤ (T ^ 6)⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [← nonzero_weight_existence_main_implication_chains_2]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith
  have h_tau_in_s : τ * S ≤ (T ^ 8)⁻¹ := by
    calc τ * S ≤ (T ^ 9)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = (T ^ 8)⁻¹ := by field_simp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  set u : ℝ := (T ^ 2)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have eta_in_interval : u ≤ 1 / 4 := by
    rw [hu, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have nonzero_weight_existence_main_implication_chains_2 : (T ^ 6)⁻¹ = u ^ 3 := by rw [hu, inv_pow, ← pow_mul]
  have opaque_ten_hypothesis_implication_chain : (T ^ 8)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [nonzero_weight_existence_main_implication_chains_2] at im_lower_bound_relaxation
  rw [opaque_ten_hypothesis_implication_chain] at h_tau_in_s
  nlinarith [pow_pos hu0 2, pow_pos hu0 3, pow_pos hu0 4]

private theorem main_inequality_bound_bijective_pairing_existence {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {h_cost τ : ℝ}
    (hΛ : h_cost ≤ sc.T ^ (1 / 100 : ℝ)) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ (sc.T ^ 9)⁻¹) {s : ℝ} (hs : 1 ≤ s) :
    2 * (h_cost * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + zmod_equidistribution_main.sieve_decay_power sc 3) +
        (h_cost + 20) * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h τ (sc.T ^ (1 / 1000 : ℝ)) + (4 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 1) * s ≤
      zmod_equidistribution_main.sieve_decay_power sc 9 * s := by
  have lam_ge_hundred : (100 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have h_sc_bound_4 : (11 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    exact le_trans (by norm_num) h1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have padic_val_bound : ∀ {x : ℝ}, x ≤ 1 → sc.T ^ x ≤ sc.T := fun hx => by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx hx
  have hS : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := padic_val_bound (by norm_num)
  have hS0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have k_j_bound := inverse_power_decay_modular_polynomial_evaluation_bounds (by linarith) (by positivity) le_rfl hS hS0
  have h_aeval_ne_zero_6 := inverse_power_decay_modular_polynomial_evaluation_bounds (by linarith) g_nonzero_tau hτ hS hS0
  have h_trivial_implies_inclusion : h_cost ≤ sc.T := le_trans hΛ (padic_val_bound (by norm_num))
  have sqrt_nonneg_expr : (0 : ℝ) ≤ additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have kappa_bound : (0 : ℝ) ≤ additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h τ (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have h_inv_sq_bound : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by field_simp
  have hA : h_cost * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
    rw [← h_inv_sq_bound]; exact mul_le_mul h_trivial_implies_inclusion k_j_bound sqrt_nonneg_expr valuation_subring_integral.le
  have hB : (h_cost + 20) * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h τ (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * sc.T⁻¹ := by
    rw [← h_inv_sq_bound, ← mul_assoc]; exact mul_le_mul (by linarith) h_aeval_ne_zero_6 kappa_bound (by linarith)
  have h_sum_bound_3 : ∀ k : ℕ, zmod_equidistribution_main.sieve_decay_power sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun _ => rfl
  have h_component_weight_3 : ∀ k : ℕ, k ≤ 4 → zmod_equidistribution_main.sieve_decay_power sc k ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := fun k hk => by
    rw [h_sum_bound_3, h_sum_bound_3]
    apply Real.rpow_le_rpow_of_exponent_le analytic_approx
    apply neg_le_neg
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h_one_le_t_pow_2 : sc.T⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    rw [h_sum_bound_3, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hd_one_one : 11 * zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    have hp : (11 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) :=
      le_trans h_sc_bound_4 (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
    rw [h_sum_bound_3, h_sum_bound_3]
    calc 11 * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) ≤
          sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [← Real.rpow_add valuation_subring_integral]; ring_nf
  have he1 := h_component_weight_3 1 (by norm_num)
  have h_ratio_bound_6 := h_component_weight_3 3 (by norm_num)
  have he0 : (0 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by rw [h_sum_bound_3]; positivity
  have bound_30_le : (0 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by rw [h_sum_bound_3]; positivity
  have inv_pos_bound : (0 : ℝ) ≤ sc.T⁻¹ := by positivity
  have hs0 : (0 : ℝ) ≤ s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hs (add_nonneg (add_nonneg inv_pos_bound bound_30_le) inv_pos_bound)]

private theorem parameter_constraints_from_hypotheses {ce c : ℕ} (hce : 20 ≤ ce) (hc : 3000 ≤ c) {Θ B x : ℝ} {sc : sieve_parameter_context} {h η : ℝ}
    {M : ℕ} (hS : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h) (hst : threshold_conditions c Θ sc h η M) :
    zmod_equidistribution_main.sieve_condition sc ∧ Θ ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Θ * (sc.T ^ 10)⁻¹ ≤ (sc.T ^ 9)⁻¹ ∧ 1 ≤ sc.T := by
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hst.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_theta_ge_100
  have house_pow_le_pow_house : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound hc) hst.pow_le
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ h_defect_lower_bound (by norm_num)) house_pow_le_pow_house
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans h_defect_lower_bound h_scaled_bound_le_threshold
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have v_le_bound_expr : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ := by linarith
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) house_pow_le_pow_house
  refine ⟨⟨?_, le_trans hst.param_b_n_k_product v_le_bound_expr, ?_⟩, v_le_bound_expr, ?_, analytic_approx⟩
  · calc (10 : ℝ) ^ 5000 ≤ (10 : ℝ) ^ 6000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (100 : ℝ) ^ 3000 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      _ ≤ Θ ^ 3000 := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 _
      _ ≤ sc.T := house_pow_le_pow_house
  · rw [hS.minimal_poly_degree_equals_height, Real.rpow_neg valuation_subring_integral.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hce)
  · calc Θ * (sc.T ^ 10)⁻¹ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right h_scaled_bound_le_threshold (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp

theorem asymptotic_le_bound_existence (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → grid_function_type)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ Y : solution_data_structure_sieve_construction_estimates w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em,
    ∀ ζ : ∀ α, structure_with_cell_distance_bound w sc q₃ ((b α).iterative_join h η), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le box_pair_second_component_update (zmod_equidistribution_main.lift_to_product_zmod (1 / 2) (fun _ : σ => q₂) Y.y) (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
        ((C * δ₁ + C * em + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨zeta_approximation, left_kernel_of_one_minus_eps⟩ := galois_field_main_existence.main_existence_theorem_galois_field_main_existence hH
  obtain ⟨h_frame_existence, hM⟩ := existence_of_threshold_bijective_pairing_existence hH
  refine ⟨max (max zeta_approximation h_frame_existence) 20, 3, fun ce hce => ?_⟩
  obtain ⟨vec_to_int, h_extra_6⟩ := left_kernel_of_one_minus_eps ce (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hce)
  obtain ⟨mixed_convex_flow, hcM⟩ := hM ce (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hce)
  refine ⟨max (max vec_to_int mixed_convex_flow) 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y ζ hζ
  obtain ⟨hT, h_scaled_bound_le_threshold, h_100_le_pow9, analytic_approx⟩ :=
    parameter_constraints_from_hypotheses (le_trans (le_max_right _ _) hce) (le_trans (le_max_right _ _) hc) H.transcendental_adjoin_dedekind_finite H.step
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names h_scaled_bound_le_threshold
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have hle : ∀ {u v : ℕ}, (u : ℝ) * sc.T ^ 10 ≤ v → (u : ℝ) ≤ v := fun h' =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) h'
  have h_q_bound_5 : (q₃ : ℝ) ≤ q₁' := hle H.cubic_bound
  have h_q1_leq_q1 : (q₁' : ℝ) ≤ q₁ := hle H.q1_scaled_le_q1
  have h_q1_le_q_3 : (q₁ : ℝ) ≤ q := hle H.q1_t_pow_le_q
  have nonvanishing_log_representation : ∀ (u : ℕ) [NeZero u], (u : ℝ) ≤ q → Real.log u ≤ sc.T ^ (1 / 1000 : ℝ) := fun u _ hu => by
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne u))
    exact le_trans (Real.log_le_log hu0 hu) (le_trans H.log_q_le_t h_scaled_bound_le_threshold)
  have option_product_coproduct_index := h_extra_6 c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o e U δ δ₁ cost_structure h_cost em H
  have J₁ : ∀ α, w.field_sieve_data sc q₁ ((b α).iterative_join h η) := fun α =>
    (option_product_coproduct_index α q₁ (le_trans h_q_bound_5 h_q1_leq_q1) h_q1_le_q_3).some
  have J₁' : ∀ α, w.field_sieve_data sc q₁' ((b α).iterative_join h η) := fun α =>
    (option_product_coproduct_index α q₁' h_q_bound_5 (le_trans h_q1_leq_q1 h_q1_le_q_3)).some
  have J₀ : ∀ α, w.field_sieve_data sc q ((b α).iterative_join h η) := fun α =>
    (option_product_coproduct_index α q (le_trans h_q_bound_5 (le_trans h_q1_leq_q1 h_q1_le_q_3)) le_rfl).some
  choose ζ₁ h_zeta_property hζ₁ using fun α => zmod_equidistribution_main.exists_zeta_with_given_properties hT (nonvanishing_log_representation q₁ h_q1_le_q_3) (J₁ α)
  choose h_27 h_zeta_props_2 cost_bound_hypothesis using fun α => zmod_equidistribution_main.exists_zeta_with_given_properties hT (nonvanishing_log_representation q₁' (le_trans h_q1_leq_q1 h_q1_le_q_3)) (J₁' α)
  have h1 := zmod_equidistribution_main.leq_pair_projection_error_bound (q := fun _ : σ => q) (q' := fun _ : σ => q₂) (q₁ := fun _ : σ => q₁)
    (q₁' := fun _ : σ => q₁') (1 / 2) Y.y _ (Y.upper ζ₁ hζ₁) Y.mod hT hσ (fun _ => H.q1_t_pow_le_q)
    (fun _ => H.quadratic_form_bound) (fun _ => H.q1_scaled_le_q1)
  have hq4 : (q₁' : ℝ) * sc.T ^ 4 ≤ q₁ := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ analytic_approx (by norm_num)) (Nat.cast_nonneg _)) H.q1_scaled_le_q1
  have h2 := matrix_word_data.le_approximate_triangle_y h1 (convexity_scaling_bounds.main_convexity_bound (q := fun _ : σ => q₁)
    (q' := fun _ : σ => q₁') (Q := fun _ : σ => q) hT hσ ζ₁ h_27 hζ₁ cost_bound_hypothesis (fun _ => hq4) (fun _ => H.q1_t_pow_le_q)
    (fun _ => nonvanishing_log_representation q le_rfl) J₀ J₁ J₁')
  have hfc : ∀ α, Le (zmod_equidistribution_main.zmod_add_from_other_mod q₁' q₃) (h_27 α).toapproximation_data_field_sieve_construction (ζ α).toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 1) := fun α => by
    rw [h_zeta_props_2 α]
    exact zmod_equidistribution_main.l2_comparison_with_zeta (fun _ _ => le_rfl) (J₁' α) (J₁' α) H.q1_scaled_le_q1 (nonvanishing_log_representation q₁ h_q1_le_q_3) (J₁ α) (hζ α)
      H.cubic_bound (nonvanishing_log_representation q₁' (le_trans h_q1_leq_q1 h_q1_le_q_3)) hT
  have hpi : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_27 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
      (Real.sqrt (∑ _α : σ, zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2)) := matrix_word_data.le_pi_root_sum_square hfc
  have preservation := surjection_transfer.le_transfer_along_surjection (matrix_word_data.smul_le_mono hpi (1 / 2))
    (prod_snd_is_valid (Φ := Box fun _ : σ => q₁)) (act' := box_pair_partial_map) box_pair_map_bijective (fun _ _ => rfl)
  have hpz := surjection_transfer.le_invariant_measure_zero_error (w := w) (act := (box_pair_partial_map : _ → (Box fun _ : σ => q₃) → _)) box_pair_map_bijective
    (1 / 2) (Prod.fst : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') → _) (fun _ _ => rfl)
  have bound_add_diophantine_approximation_bounds_7 := matrix_word_data.le_additivity hpz preservation
  have height_product_bound_height_invariance_and_dependence : approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.scaled_cycle (1 / 2)) (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_27 α).toapproximation_data_field_sieve_construction)) =
      matrix_word_data.add (perturbed_element_construction (1 / 2) Prod.fst (zero_2 : approximation_data_field_sieve_construction w ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))))
        (preimage_2 Prod.snd prod_snd_is_valid (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_27 α).toapproximation_data_field_sieve_construction))) := by
    apply eq_of_same_Y
    funext Z
    simp [approximation_data_field_sieve_construction.box, approximation_data_field_sieve_construction.pair_apply_x, matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, perturbed_element_construction, zero_2, preimage_2, approximation_data_field_sieve_construction.preimage_2, approximation_data_field_sieve_construction.scaled_cycle, approximation_data_field_sieve_construction.smul]
  have house_zero_eq_zero_house_function_and_theta_polynomials : matrix_word_data.add (zero_2 : approximation_data_field_sieve_construction w (Box fun _ : σ => q₃)) (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) =
      approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) := by
    apply eq_of_same_Y
    funext X
    simp [matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, zero_2]
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, ← height_product_bound_height_invariance_and_dependence] at bound_add_diophantine_approximation_bounds_7
  have hMod := hcM c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
  have h_q1_pos_3 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have h_t_pow_pos_2 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have g_nonzero_tau : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * q₃ / q₁' := by positivity
  have tau_upper_bound_2 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ (sc.T ^ 9)⁻¹ := by
    have h3 : (q₃ : ℝ) / q₁' ≤ (sc.T ^ 10)⁻¹ := by
      rw [div_le_iff₀ h_q1_pos_3]
      calc (q₃ : ℝ) = q₃ * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
        _ ≤ q₁' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right H.cubic_bound (inv_nonneg.mpr h_t_pow_pos_2.le)
        _ = (sc.T ^ 10)⁻¹ * q₁' := mul_comm _ _
    calc (Fintype.card σ : ℝ) * q₃ / q₁' = (Fintype.card σ : ℝ) * ((q₃ : ℝ) / q₁') := mul_div_assoc _ _ _
      _ ≤ Θ * (sc.T ^ 10)⁻¹ :=
          mul_le_mul H.step.names h3 (by positivity) (le_trans (by norm_num) H.step.ge)
      _ ≤ _ := h_100_le_pow9
  have hτ1 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ 1 := le_trans tau_upper_bound_2 (inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx))
  have hW := box_product_counting_bounds.collision_count_bound (σ := σ) q q₂ q₁ q₁' q₃ (by exact_mod_cast h_q_bound_5)
  have h3 := matrix_word_data.le_composition_bound (act := zmod_equidistribution_main.pair_componentwise_add) (box_pair_partial_map := box_pair_partial_map) (zmod_shift_add_2 := box_pair_second_component_update) h2 bound_add_diophantine_approximation_bounds_7 box_pairing_bijective_bijective_pairing_existence g_nonzero_tau hτ1
    (by convert hW) hMod
  refine matrix_word_data.le_monotone_in_delta h3 ?_
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) := by
    have : (1 : ℝ) ≤ Fintype.card σ := by
      have := Fintype.card_pos_iff.mpr H.nonempty
      exact_mod_cast this
    exact Real.one_le_sqrt.mpr this
  have h_kronecker : (0 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _α : σ, zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2) = zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h_kronecker,
      mul_comm]
  have htail := main_inequality_bound_bijective_pairing_existence hT H.le_t_pow g_nonzero_tau tau_upper_bound_2 hs1
  rw [hsq]
  rw [H.cost_structure_2]
  have hem := mul_le_mul_of_nonneg_left hs1 H.h_em_nonneg
  have hd := mul_nonneg H.delta_nonneg_3 (le_trans zero_le_one hs1)
  norm_num
  nlinarith [htail, hem, hd]

end spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence
