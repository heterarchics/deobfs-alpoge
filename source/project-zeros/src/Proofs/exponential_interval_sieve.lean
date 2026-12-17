module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_filter_construction
public import Proofs.good_exponent_existence
public import Proofs.independent_rename_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

def filter_union_over_range (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp (((i₀ + uniform_zero_bound : ℕ) : ℝ) * g.η))

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} in
def sieve_construction {sc' : sieve_parameter_context} {κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)] {a : ℕ → ℝ → ℝ≥0}
    (ϖ : ℝ≥0) (R' : ℕ) (K : ∀ i, w.field_sieve_data sc' (Q' i) a) : approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q') :=
  matrix_word_data.scale_tower (5 * m) (scaled_combination_filter ϖ R' fun v => filter_construction_from_bijective (κ := κ) K v)

private theorem monotone_in_threshold_sieve_constructions {ω : prime_weight_structure} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.frame_prop_condition Y ζ) (hζ : ζ ≤ ζ') : ω.frame_prop_condition Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem power_transfer_property_sieve_constructions {c k j : ℕ} {sc : sieve_parameter_context} {g : Parameters} {T : ℝ} (hW : integral_section_main c sc g T) (analytic_approx : 1 ≤ T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : integral_section_main j sc g (T ^ k) := by
  obtain ⟨hK, k_eta_bound_2, h_bound_122, hlo, hΛ, h_decomp_component_2, volume_real_thin_eq, h_bound_plus_kappa⟩ := hW
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have h_product_ge_one : 1 ≤ g.β * T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_indep_family_2 : T ≤ T ^ k := le_self_pow₀ analytic_approx (by omega)
  have house_pow_le_pow_house : (T ^ k) ^ j ≤ T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ analytic_approx hkj
  have hb : (g.β * T ^ k) ^ j ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ^ k ≤ (g.β * T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by omega)) (by positivity)
    calc (g.β * T ^ k) ^ j ≤ ((g.β * T) ^ k) ^ j := pow_le_pow_left₀ (by positivity) h1 j
      _ = (g.β * T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ (g.β * T) ^ c := pow_le_pow_right₀ h_product_ge_one hkj
  refine ⟨hK.trans h_indep_family_2, k_eta_bound_2.trans h_indep_family_2, house_pow_le_pow_house.trans h_bound_122, hb.trans hlo, hb.trans hΛ, h_decomp_component_2,
    monotone_in_threshold_sieve_constructions volume_real_thin_eq (inv_anti₀ (by positivity) house_pow_le_pow_house), h_bound_plus_kappa⟩

private theorem log_inequality_monotone {n m : ℕ} {Y X : ℝ} (hm : m ≤ n) (hX : 0 ≤ X) (h : n * Real.log Y ≤ X) :
    m * Real.log Y ≤ X := by
  rcases le_or_gt 0 (Real.log Y) with hY | hY
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY).trans h
  · have h0 : (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
    linarith

private def reduce_scale (sc : sieve_parameter_context) (m k : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k)
    (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4) (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : sieve_parameter_context :=
  { sc with
    n := m
    n_at_least_one := h1
    log_bound_34 := log_inequality_monotone hm (by linarith [sc.sc_T_lower_bound]) sc.log_bound_34
    e := (sc.T ^ k)⁻¹
    chain_edge_lengths_positive := inv_pos.2 (pow_pos (by linarith [sc.sc_T_lower_bound]) k)
    linear_log_cubic_bound := by
      rw [one_div]
      exact inv_anti₀ (by linarith [sc.sc_T_lower_bound]) (le_self_pow₀ (by linarith [sc.sc_T_lower_bound]) (by omega))
    tau_le_bound_2 := hτ
    scale_bound := hΛ }

private theorem property_preserved_under_restriction {c j k m : ℕ} {sc : sieve_parameter_context} {g : Parameters} (h : filter_condition_structure c sc g) (hj : j ≤ c) (hjk : j ≤ k)
    (h_pow_bound_10 : 20 ≤ k) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k) (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4)
    (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : filter_condition_structure j (reduce_scale sc m k h1 hm hk hτ hΛ) g := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  obtain ⟨t_plus_s1_ne, h_sep, -⟩ := h.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  obtain ⟨⟨⟨-, term_dkpmwk⟩, hW⟩, h_det_norm_lower_bound, term_puulbx, -⟩ := h
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have he : (sc.T ^ k)⁻¹ ≤ (sc.T ^ j)⁻¹ := inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx hjk)
  have h_norm_bound_28 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := log_inequality_monotone hm (Real.rpow_nonneg valuation_subring_integral.le _) h_sep
  have h_e2_nonneg : (sc.T ^ k)⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg valuation_subring_integral.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx h_pow_bound_10)
  exact ⟨⟨⟨he, term_dkpmwk⟩, integral_section_main.property_downward_in_c hW analytic_approx hj⟩, (pow_le_pow_right₀ beta_in_t hj).trans h_det_norm_lower_bound,
    (pow_le_pow_right₀ wronskian_valuation_bounds_2 hj).trans term_puulbx, ⟨t_plus_s1_ne, h_norm_bound_28, h_e2_nonneg⟩⟩

private theorem interval_def_unfold (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) : sieve_filter_construction.filter_union_over_range g i₀ kl uniform_zero_bound = filter_union_over_range g i₀ kl uniform_zero_bound := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.h_eta_pos_4.le)) g.beta_pos_x.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + uniform_zero_bound)
  unfold sieve_filter_construction.filter_union_over_range filter_union_over_range
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, Parameters.pairing_map, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

theorem main_sieve_existence_sieve_constructions (hH : uniform_nonempty_property) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    (∀ (α : is_norm_on_R2 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.field_sieve_data sc Q₀ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α))) →
    ∀ pairwise_ord_bounded : ℝ, Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∃ (R' : ℕ) (sc' : sieve_parameter_context) (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 ∧
      filter_condition_structure c' sc' g ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.n = m ∧
      modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c') Q' ∧ (∀ i, pairwise_ord_bounded * (g.β * sc.T) ^ c' ≤ Q' i) ∧
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧ (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      Nonempty (∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q' α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α)) ∧
      Nonempty (∀ i, w.field_sieve_data sc' (Q' i)
        (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0)))) ∧
      ∃ B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q', uniform_random_variable B := by
  obtain ⟨isogeny_relation_ideal, vec_to_int, left_kernel_of_one_minus_eps⟩ := sieve_filter_construction.exists_intermediate_moduli hH c'
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 3000 * (vec_to_int + c' + 21) * (vec_to_int + 1) := ⟨_, rfl⟩
  have hD : 3000 * (vec_to_int + c' + 21) ≤ c := by
    rw [hc]
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have orthogonality_condition : (vec_to_int + c' + 20) * vec_to_int ≤ c := by
    have hA : (vec_to_int + c' + 21) * (vec_to_int + 1) ≤ c := by
      rw [hc, mul_assoc]
      exact le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)
    exact (Nat.mul_le_mul (by omega) (by omega)).trans hA
  clear hc
  have h_pow_ne_zero_5 : (vec_to_int + c' + 20 + 1) * 20 ≤ c := by linarith
  refine ⟨isogeny_relation_ideal + 1, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS h_sig_le_lam pairwise_ord_bounded h_lifted_eval_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hW := hE.beta_T_bounds.2
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have h_min_spec : (0 : ℝ) < sc.G := by linarith
  have hm1 : 1 ≤ m := hS.m_ge_one
  have hmn : m ≤ sc.n := hS.m_le_r.trans hS.r_le_n
  have from_membership : 1 ≤ vec_to_int + c' + 20 := by omega
  have factorial_degree_bound : sc.T ^ (vec_to_int + c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have valued_unique_under_divisibility : sc.e ≤ (sc.T ^ (vec_to_int + c' + 20))⁻¹ := hE.beta_T_bounds.1.1.trans (inv_anti₀ (pow_pos valuation_subring_integral _) factorial_degree_bound)
  have hτ' : sc.τ ≤ ((sc.T ^ (vec_to_int + c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le)
      (div_le_div_of_nonneg_right valued_unique_under_divisibility valuation_subring_integral.le) 4)
  have h_lambda_nonneg_2 : (sc.G / (sc.T ^ (vec_to_int + c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h1 : sc.G * sc.T ^ (vec_to_int + c' + 20) ≤ sc.G ^ (vec_to_int + c' + 20 + 1) := by
      rw [show sc.G ^ (vec_to_int + c' + 20 + 1) = sc.G * sc.G ^ (vec_to_int + c' + 20) from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ valuation_subring_integral.le sc.t_upper_bound _) h_min_spec.le
    calc (sc.G / (sc.T ^ (vec_to_int + c' + 20))⁻¹) ^ 20 = (sc.G * sc.T ^ (vec_to_int + c' + 20)) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G ^ (vec_to_int + c' + 20 + 1)) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
      _ = sc.G ^ ((vec_to_int + c' + 20 + 1) * 20) := (pow_mul _ _ _).symm
      _ ≤ sc.G ^ c := pow_le_pow_right₀ wronskian_valuation_bounds_2 h_pow_ne_zero_5
      _ ≤ sc.ω.Λ := hE.scale_bound
  have h_nonneg_product_37 : filter_condition_structure vec_to_int (reduce_scale sc m (vec_to_int + c' + 20) hm1 hmn from_membership hτ' h_lambda_nonneg_2) g :=
    property_preserved_under_restriction hE (by omega) (by omega) (by omega) hm1 hmn from_membership hτ' h_lambda_nonneg_2
  have h_special_derivation : filter_condition_structure c' (reduce_scale sc m (vec_to_int + c' + 20) hm1 hmn from_membership hτ' h_lambda_nonneg_2) g :=
    property_preserved_under_restriction hE (by omega) (by omega) (by omega) hm1 hmn from_membership hτ' h_lambda_nonneg_2
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have hε0 := hS.ε_pos
  have c_plus_eps_pos : (1 : ℝ) ≤ ((isogeny_relation_ideal + 1 : ℕ) : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    push_cast
    linarith [(Nat.cast_nonneg isogeny_relation_ideal : (0 : ℝ) ≤ isogeny_relation_ideal), hS.epsilon_upper_bound_one_over_hundred]
  have hS' : lifting_structure_weighted_triple_approximation isogeny_relation_ideal vec_to_int (reduce_scale sc m (vec_to_int + c' + 20) hm1 hmn from_membership hτ' h_lambda_nonneg_2) g ε Θ m κ m N ϖ i₀ kl uniform_zero_bound := by
    refine ⟨hS.ε_pos, hS.epsilon_upper_bound_one_over_hundred, hS.eta_bound_7, hS.kappa_threshold, le_rfl, hm1, le_rfl, ?_, hS.kappa_le_theta_3, hS.approx_weighted_bound, hS.log_y_bound_3,
      hS.hundred_le_Theta, ?_, ?_, hS.span_bound_via_scaled_vectors, hS.h_i0_plus_w_le_k, hS.approx_weight_eq, hS.lattice_param_eq, hS.perm_commutes_with_indexing, ?_, hS.log_n_bound_2⟩
    · exact (Nat.cast_le.mpr hS.m_le_r).trans hS.r_le
    · have h := hS.constant_poly_size_bound
      push_cast at h
      linarith
    · exact (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans hS.theta_power_le_threshold
    · refine le_trans ?_ hS.n_at_least_eight
      have valuation_compat_3 : 0 ≤ (isogeny_relation_ideal : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε0.le
      have intro_hypothesis_4 : (isogeny_relation_ideal : ℝ) / ε ≤ ((isogeny_relation_ideal + 1 : ℕ) : ℝ) / ε :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hε0.le
      have h1 : ((isogeny_relation_ideal : ℝ) / ε) ^ m ≤ (((isogeny_relation_ideal + 1 : ℕ) : ℝ) / ε) ^ r :=
        (pow_le_pow_left₀ valuation_compat_3 intro_hypothesis_4 m).trans (pow_le_pow_right₀ c_plus_eps_pos hS.m_le_r)
      exact mul_le_mul h1 (pow_le_pow_right₀ analytic_approx (by omega)) (by positivity) (by positivity)
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
    have hl : (c : ℝ) * Real.log Θ ≤ Real.log sc.T := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos h_cast_nonneg_4 _) hS.theta_power_le_threshold
    have h_log_le_theta_3 : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
    have hc3 : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by linarith)
    have m_ge_three := mul_le_mul_of_nonneg_right hc3 h_log_le_theta_3
    rw [Real.rpow_def_of_pos valuation_subring_integral, ← Real.exp_log (pow_pos h_cast_nonneg_4 3), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have h_log_bound_20 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 := by
    have h4 : 4 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ, hS.hundred_le_Theta]
    rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
    · have h_m_le_theta : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.m_le_r).trans hS.r_le
      have h2 : (m : ℝ) * Real.log sc.Y ≤ Θ ^ 2 := by
        rw [sq]
        exact mul_le_mul h_m_le_theta hS.log_y_bound_3 hY (by linarith)
      linarith
    · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
      have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
      linarith
  have monic_mapped : integral_section_main vec_to_int sc g (sc.T ^ (vec_to_int + c' + 20)) := power_transfer_property_sieve_constructions hW analytic_approx from_membership orthogonality_condition
  have hb : (g.β * sc.T ^ (vec_to_int + c' + 20)) ^ vec_to_int ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (vec_to_int + c' + 20) ≤ (g.β * sc.T) ^ (vec_to_int + c' + 20) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by omega)) (by positivity)
    calc (g.β * sc.T ^ (vec_to_int + c' + 20)) ^ vec_to_int ≤ ((g.β * sc.T) ^ (vec_to_int + c' + 20)) ^ vec_to_int :=
          pow_le_pow_left₀ (by positivity) h1 vec_to_int
      _ = (g.β * sc.T) ^ ((vec_to_int + c' + 20) * vec_to_int) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_product_ge_one orthogonality_condition
  have h_scaling_factor : sc.τ ≤ ((sc.T ^ (vec_to_int + c' + 20)) ^ vec_to_int)⁻¹ := by
    have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [one_div]; exact inv_le_one_of_one_le₀ analytic_approx)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) (h1.trans he1) (by norm_num)
    have h3 : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (vec_to_int + c' + 20)) ^ vec_to_int)⁻¹ := by
      rw [← pow_mul]
      exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx orthogonality_condition)
    exact sc.tau_le_bound_2.trans (h2.trans (h1.trans (hE.beta_T_bounds.1.1.trans h3)))
  obtain ⟨Q', h_log_height_nonneg_2, hQR, hq_bound, h_log_bound_24, h_main_result_4, ⟨six_condition_conjunction_structure⟩, R', hR1, valuation_compat⟩ :=
    left_kernel_of_one_minus_eps w (reduce_scale sc m (vec_to_int + c' + 20) hm1 hmn from_membership hτ' h_lambda_nonneg_2) g h_nonneg_product_37 ε Θ m κ m N ϖ i₀ kl uniform_zero_bound hS' h_log_bound_20
      (by show integral_section_main vec_to_int sc g ((sc.T ^ (vec_to_int + c' + 20))⁻¹)⁻¹; rw [inv_inv]; exact monic_mapped)
      (by show (g.β * ((sc.T ^ (vec_to_int + c' + 20))⁻¹)⁻¹) ^ vec_to_int ≤ sc.G; rw [inv_inv]; exact hb.trans hE.lambda_at_least_100)
      (by show sc.τ ≤ ((((sc.T ^ (vec_to_int + c' + 20))⁻¹)⁻¹) ^ vec_to_int)⁻¹; rw [inv_inv]; exact h_scaling_factor)
      pairwise_ord_bounded h_lifted_eval_bound
  have h_log_q_bound_4 : ∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (h_log_bound_24 i).trans (half_le_self (Real.rpow_nonneg valuation_subring_integral.le _))
  obtain ⟨B, -, -, hB, -⟩ := exists_power_r_divisors (ultrametric_germ_davenport (κ := κ) Q') ∅
  refine ⟨R', reduce_scale sc m (vec_to_int + c' + 20) hm1 hmn from_membership hτ' h_lambda_nonneg_2, Q', h_log_height_nonneg_2, hR1, valuation_compat, h_special_derivation, rfl, rfl, rfl, rfl, h_main_result_4, ?_,
    hq_bound, h_log_bound_24, ?_, ?_, B, hB⟩
  · intro i
    have h_product_pos : (0 : ℝ) ≤ (g.β * sc.T) ^ c' := pow_nonneg (by positivity) c'
    calc pairwise_ord_bounded * (g.β * sc.T) ^ c' ≤ max 1 pairwise_ord_bounded * (g.β * sc.T) ^ c' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h_product_pos
      _ ≤ Q' i := hQR i
  · exact ⟨fun α => (h_sig_le_lam α (Q' α.2) (hq_bound _) (h_log_q_bound_4 _)).some⟩
  · rw [← interval_def_unfold g i₀ kl uniform_zero_bound]
    exact ⟨six_condition_conjunction_structure⟩

end spectral_character_approximation.Filter
