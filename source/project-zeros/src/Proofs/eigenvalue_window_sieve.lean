module

public import Proofs.zmod_tuple_bijections
public import Proofs.admissibility_rescaling
public import Proofs.scaled_scheme_existence
public import Proofs.modular_decay_bound
public import Proofs.tower_shift_distance_bound
public import Proofs.shifted_convolution_bound
public import Proofs.weighted_integral_cone
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
public import Proofs.good_regime_eventual_bounds
public import Proofs.independent_family_props
public import Proofs.finset_sum_pair_ops
public import Proofs.entropy_sieve_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.diophantine_approximation_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem g_fiber_injective {g : Parameters} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.pairing_map i) (h' : μ ∈ g.pairing_map i') : i = i' := by
  simp only [Parameters.pairing_map, Set.mem_Ioc] at h h'
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  by_contra kernel_nonzero_2
  rcases Nat.lt_or_gt_of_ne kernel_nonzero_2 with hlt | hlt
  · have hle : ((i : ℝ) + 1) * g.η ≤ (i' : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h.2, h'.1]
  · have hle : ((i' : ℝ) + 1) * g.η ≤ (i : ℝ) * g.η := by
      have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h'.2, h.1]

private theorem window_function_characterization {g : Parameters} {κ m : ℕ} {i₀ kl uniform_zero_bound : ℕ} (α : is_norm_on_R2 κ m) (j : ℕ) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.pairing_map i) :
    weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j μ = if i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound) ∧
      ((i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)) then 1 else 0 := by
  unfold weighted_sum_sieve_constructions
  by_cases hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound)
  · rw [Finset.sum_eq_single_of_mem i hi]
    · by_cases hc : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)
      · rw [if_pos hc, if_pos ⟨hi, hc⟩, Set.indicator_of_mem hμ]; rfl
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · intro b _ hb
      split_ifs
      · exact Set.indicator_of_notMem (fun h => hb (g_fiber_injective h hμ)) _
      · rfl
  · rw [if_neg (fun h => hi h.1)]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    split_ifs
    · exact Set.indicator_of_notMem (fun h => hi (g_fiber_injective h hμ ▸ hb)) _
    · rfl

private theorem window_function_bounded_by_one {g : Parameters} {κ m : ℕ} {i₀ kl uniform_zero_bound : ℕ} (α : is_norm_on_R2 κ m) (j : ℕ) (μ : ℝ) :
    weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j μ ≤ 1 := by
  by_cases h : ∃ i, μ ∈ g.pairing_map i
  · obtain ⟨i, hi⟩ := h
    rw [window_function_characterization α j hi]
    split_ifs <;> simp
  · push_neg at h
    unfold weighted_sum_sieve_constructions
    rw [Finset.sum_eq_zero (fun b _ => by split_ifs <;> simp [Set.indicator_of_notMem (h b)])]
    exact zero_le_one

private theorem window_function_is_valid {g : Parameters} {κ m : ℕ} {i₀ kl uniform_zero_bound : ℕ} (α : is_norm_on_R2 κ m) :
    decreasing_truncated_sequence_prop m (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => window_function_bounded_by_one α j μ⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold weighted_sum_sieve_constructions
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold weighted_sum_sieve_constructions
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h1 : (i₀ ≤ i ∧ (α.2 : ℕ) + (j + 1) < m) ∨ (i < i₀ ∧ j + 1 < m)
    · have h2 : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold weighted_sum_sieve_constructions
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg (by omega)]

private theorem window_function_in_kerbert_space {g : Parameters} {κ m : ℕ} {i₀ kl uniform_zero_bound : ℕ} (hK : i₀ + uniform_zero_bound ≤ g.K) (α : is_norm_on_R2 κ m) :
    g.consistent_weighting (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => by rw [window_function_characterization α j hμ, window_function_characterization α j hμ'], fun j μ h => ?_⟩
  unfold weighted_sum_sieve_constructions
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have h_dim_extension : i < g.K := by
    have := (Finset.mem_Ico.1 hi).2
    omega
  split_ifs
  · exact Set.indicator_of_notMem (h i h_dim_extension) _
  · rfl

private theorem window_function_support_in_eigenvalue_set {g : Parameters} {κ m : ℕ} {i₀ kl uniform_zero_bound : ℕ} (exists_compatible_beta : kl ≤ i₀) (α : is_norm_on_R2 κ m) (j : ℕ) (μ : ℝ)
    (h : weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ - kl + (kl + uniform_zero_bound)), μ ∈ g.pairing_map i := by
  unfold weighted_sum_sieve_constructions at h
  obtain ⟨i, hi, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : i₀ - kl + (kl + uniform_zero_bound) = i₀ + uniform_zero_bound := by omega
  refine ⟨i, heq ▸ hi, ?_⟩
  split_ifs at kernel_nonzero_2
  · by_contra hμ
    exact kernel_nonzero_2 (Set.indicator_of_notMem hμ _)
  · exact absurd rfl kernel_nonzero_2

private theorem exp_one_fifth_le_five_fourths : Real.exp (1 / 5) ≤ 5 / 4 := by
  have h1 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < (5 / 4 : ℝ) ^ 5 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  by_contra hlt
  push_neg at hlt
  have : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hlt.le 5
  linarith

theorem main_diophantine_approximation_bound_diophantine_approximation_5 {C c c₀ : ℕ} {sc : sieve_parameter_context} {g : Parameters} (hE : filter_condition_structure c sc g) {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl uniform_zero_bound : ℕ} (hS : lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound) (hC : 10 ≤ C) (hc : c₀ + 2 ≤ c) {q₀ : ℕ}
    (hq₀ : q₀.Prime) (h_q0_prime_bound : 4 / ε ≤ q₀) (h_q_prime_2 : (q₀ : ℝ) ≤ 10 / ε) (α : is_norm_on_R2 κ m) :
    spectral_character_approximation.smooth_number_approximation.diophantine_approximation_triple c₀ sc g q₀ (i₀ - kl) (kl + uniform_zero_bound) m (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) N := by
  obtain ⟨hR, h_det_norm_lower_bound, -, -⟩ := hE
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hε := hS.ε_pos
  have h_epsilon_bound_3 := hS.epsilon_upper_bound_one_over_hundred
  have hΘ := hS.hundred_le_Theta
  have hcc : c₀ ≤ c := by omega
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Θ := by linarith
    exact (pow_le_pow_right₀ h1 (by omega : 2 ≤ c)).trans hS.theta_power_le_threshold
  have h_scaled_bound_le_threshold : 10 * Θ ≤ sc.T := by nlinarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hR.2.2.2.1
  have mem_iunion_witness : (q₀ : ℝ) ≤ sc.T := by
    have : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.approx_weighted_bound (by norm_num)
    linarith
  have exists_compatible_beta := hS.span_bound_via_scaled_vectors
  have h_bdd_support := hS.h_i0_plus_w_le_k
  refine ⟨main_hypothesis_bundle_main_sieve_estimate.mono hcc hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ analytic_approx) hcc).trans h_det_norm_lower_bound, hq₀,
    mem_iunion_witness, by omega, ?_, hS.m_le_r.trans hS.r_le_n, window_function_is_valid α, window_function_bounded_by_one α, window_function_in_kerbert_space h_bdd_support α,
    window_function_support_in_eigenvalue_set exists_compatible_beta α, ?_, ?_⟩
  ·
    have hη := g.h_eta_pos_4
    have h_bound_117 := hS.eta_bound_7
    have h_log_nonneg_59 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hε]; linarith)
    have kl_lower_bound : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [hS.perm_commutes_with_indexing]; exact Nat.ceil_lt_add_one (div_nonneg h_log_nonneg_59 hη.le)
    have val_lt_log : (uniform_zero_bound : ℝ) < Real.log 2 / g.η + 1 := by
      rw [hS.lattice_param_eq]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
    have hL : ((kl + uniform_zero_bound : ℕ) : ℝ) * g.η ≤ Real.log ε⁻¹ + Real.log 2 + 1 / 5 := by
      push_cast
      have e1 : (kl : ℝ) * g.η ≤ Real.log ε⁻¹ + g.η := by
        have := mul_le_mul_of_nonneg_right kl_lower_bound.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      have e2 : (uniform_zero_bound : ℝ) * g.η ≤ Real.log 2 + g.η := by
        have := mul_le_mul_of_nonneg_right val_lt_log.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      nlinarith
    calc Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * g.η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 1 / 5) :=
          Real.exp_le_exp.2 hL
      _ = ε⁻¹ * 2 * Real.exp (1 / 5) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * (5 / 4) := by gcongr; exact exp_one_fifth_le_five_fourths
      _ ≤ q₀ * (1 - 1 / sc.T) := by
          have h1 : 1 - 1 / sc.T ≥ 99 / 100 := by
            rw [ge_iff_le, le_sub_comm, div_le_iff₀ (by linarith)]; nlinarith
          have h2 : 4 * ε⁻¹ ≤ q₀ := by rw [← div_eq_mul_inv]; exact h_q0_prime_bound
          have h3 : 0 ≤ ε⁻¹ := by positivity
          nlinarith
  ·
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
    have c_plus_eps_pos : (q₀ : ℝ) ≤ C / ε := by
      refine h_q_prime_2.trans (div_le_div_of_nonneg_right ?_ hε.le)
      exact_mod_cast hC
    have one_le_c_div_eps : (1 : ℝ) ≤ C / ε := integral_valued_implies_bounded_denominator.trans c_plus_eps_pos
    calc (q₀ : ℝ) ^ m * sc.T ^ c₀ ≤ (C / ε) ^ r * sc.T ^ c := by
          gcongr
          · exact (pow_le_pow_left₀ (by linarith) c_plus_eps_pos m).trans (pow_le_pow_right₀ one_le_c_div_eps hS.m_le_r)
      _ ≤ N := hS.n_at_least_eight
  · have := hS.log_n_bound_2
    nlinarith


theorem sum_sqrt_inequality_bound {ι : Type} [Fintype ι] {T e' τ H : ℝ} (y : ι → ℝ) (hT : (10 : ℝ) ^ 12 ≤ T)
    (he'0 : 0 ≤ e') (coroot_commutes_with_other_e : e' ≤ (T ^ 21)⁻¹) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ (T ^ 84)⁻¹) (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, y i ≤ (T ^ 100)⁻¹) (hM : (Fintype.card ι : ℝ) ≤ T) (hH : H ≤ T ^ 2) :
    2 * (∑ i, (70 * e' + 20 * entropy_growth_bound (2 * y i + 2 * τ) (4 * T)) +
      √(2 * ((Fintype.card ι : ℝ) * (T ^ 100)⁻¹) +
        (2 * ∑ i, (70 * e' + 20 * entropy_growth_bound (2 * y i + 2 * τ) (4 * T))) * √H)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  set u := T⁻¹ with h_u_exists_2
  have hu0 : 0 < u := inv_pos.2 valuation_subring_integral
  have hu_basis : u * T = 1 := inv_mul_cancel₀ valuation_subring_integral.ne'
  have hu1 : u ≤ ((10 : ℝ) ^ 12)⁻¹ := by
    rw [h_u_exists_2]
    exact inv_anti₀ (by positivity) hT
  have hu : u ≤ 1 / 1000 := by
    refine hu1.trans ?_
    norm_num
  have house_pow_le_pow_house : ∀ k : ℕ, (T ^ k)⁻¹ = u ^ k := fun k => by rw [h_u_exists_2, inv_pow]
  simp only [house_pow_le_pow_house] at coroot_commutes_with_other_e hτ hy
  have hgoal : u ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have h1 : T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact h1
  refine le_trans ?_ hgoal
  have third_component_4 : ∀ i, entropy_growth_bound (2 * y i + 2 * τ) (4 * T) ≤ 3 * u ^ 21 := by
    intro i
    have hx0 : 0 ≤ 2 * y i + 2 * τ := by linarith [hy0 i]
    have u_pow_le_one : u ^ 100 ≤ u ^ 84 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx : 2 * y i + 2 * τ ≤ 4 * u ^ 84 := by linarith [hy i]
    have h_u_power_bound : 4 * u ^ 84 ≤ 1 / 2 := by
      have : u ^ 84 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
      linarith
    have hb := additive_combinatorics_sieve.binary_entropy_sqrt_bound hx0 (hx.trans h_u_power_bound)
    have hsq : √(2 * y i + 2 * τ) ≤ 2 * u ^ 42 := by
      rw [Real.sqrt_le_left (by positivity)]
      · nlinarith [hx]
    have h_prod_ne_zero : (2 * y i + 2 * τ) * (4 * T) ≤ u ^ 42 := by
      have h1 : (2 * y i + 2 * τ) * (4 * T) ≤ 4 * u ^ 84 * (4 * T) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      have h2 : 4 * u ^ 84 * (4 * T) = 16 * u ^ 83 := by
        have : u ^ 84 = u ^ 83 * u := pow_succ u 83
        rw [this]
        calc 4 * (u ^ 83 * u) * (4 * T) = 16 * u ^ 83 * (u * T) := by ring
          _ = 16 * u ^ 83 := by rw [hu_basis, mul_one]
      have h3 : 16 * u ^ 83 ≤ u ^ 42 := by
        have h5 : u ^ 83 = u ^ 42 * u ^ 41 := by rw [← pow_add]
        have reduction_coordinate_height_dichotomy : u ^ 41 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
        have h7 : 0 ≤ u ^ 42 := by positivity
        rw [h5]
        nlinarith
      linarith
    unfold entropy_growth_bound
    rw [Real.sqrt_le_left (by positivity)]
    · have : (3 * u ^ 21) ^ 2 = 9 * u ^ 42 := by ring
      rw [this]
      have z_sub_x_ne_zero : 0 ≤ u ^ 42 := by positivity
      linarith
  have unit_factorization_cond : u ≤ 1 := by linarith
  have h_sqrt_nonneg : ∀ i, 0 ≤ entropy_growth_bound (2 * y i + 2 * τ) (4 * T) := fun i => by unfold entropy_growth_bound; positivity
  set E := ∑ i, (70 * e' + 20 * entropy_growth_bound (2 * y i + 2 * τ) (4 * T)) with h_etale_chart_2
  have h_e_eq_zero : 0 ≤ E := Finset.sum_nonneg (fun i _ => by have := h_sqrt_nonneg i; positivity)
  have h_mul_vec_zero : (Fintype.card ι : ℝ) * u ≤ 1 := by
    calc (Fintype.card ι : ℝ) * u ≤ T * u := mul_le_mul_of_nonneg_right hM hu0.le
      _ = 1 := by rw [mul_comm]; exact hu_basis
  have omega1_relation : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hE : E ≤ 130 * u ^ 20 := by
    have h1 : E ≤ ∑ _i : ι, 130 * u ^ 21 := Finset.sum_le_sum (fun i _ => by
      have := third_component_4 i
      linarith)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) * (130 * u ^ 21) = 130 * u ^ 20 * ((Fintype.card ι : ℝ) * u) := by ring
    have h3 : 0 ≤ 130 * u ^ 20 := by positivity
    nlinarith
  have h_exp_bound_35 : √H ≤ T := by
    rw [Real.sqrt_le_left valuation_subring_integral.le]
    exact hH
  rw [house_pow_le_pow_house 100]
  have opaque_X_property_from_group_data : 2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H ≤ u ^ 18 := by
    have h1 : E * √H ≤ 130 * u ^ 20 * T := mul_le_mul hE h_exp_bound_35 (Real.sqrt_nonneg _) (by positivity)
    have h2 : 130 * u ^ 20 * T = 130 * u ^ 19 := by
      calc 130 * u ^ 20 * T = 130 * u ^ 19 * (u * T) := by ring
        _ = 130 * u ^ 19 := by rw [hu_basis, mul_one]
    have h3 : (Fintype.card ι : ℝ) * u ^ 100 ≤ u ^ 99 := by
      have : (Fintype.card ι : ℝ) * u ^ 100 = u ^ 99 * ((Fintype.card ι : ℝ) * u) := by ring
      rw [this]
      have : 0 ≤ u ^ 99 := by positivity
      nlinarith
    have h4 : u ^ 99 ≤ u ^ 19 := pow_le_pow_of_le_one hu0.le unit_factorization_cond (by norm_num)
    have h5 : u ^ 19 = u ^ 18 * u := pow_succ u 18
    have reduction_coordinate_height_dichotomy : 0 ≤ u ^ 18 := by positivity
    have h7 : u ^ 18 * u ≤ u ^ 18 * (1 / 1000) := mul_le_mul_of_nonneg_left hu reduction_coordinate_height_dichotomy
    nlinarith
  have hs : √(2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H) ≤ u ^ 9 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ u ^ 18 := opaque_X_property_from_group_data
      _ = (u ^ 9) ^ 2 := by ring
  have h_sub_ne_zero : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le unit_factorization_cond (by norm_num)
  have h_pow_le_pow_48 : u ^ 20 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le unit_factorization_cond (by norm_num)
  have h2 : u ^ 2 ≤ u * (1 / 1000) := by
    have : u ^ 2 = u * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hu hu0.le
  nlinarith

end spectral_character_approximation.diophantine_approximation_2
