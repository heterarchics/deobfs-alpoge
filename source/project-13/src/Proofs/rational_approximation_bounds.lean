import Proofs.main_result_estimates

section

open Filter
open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param scaled_lambda)
open bounded_height_framework.E.lattice_approximation_construction (lifted_structure_exists valid_params_structure truncation_data equivalence_and_rationality_existence)

namespace main_implication_seven

variable [K : growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)]
  [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]

theorem rational_approximation_existence_under_tightness (num : lattice_approximation_construction.index_bound_condition_lattice_approximation_construction) (zero : lattice_approximation_construction.base_level_property) (succ : lattice_approximation_construction.level_inductive_step)
    (small : lattice_approximation_construction.diagonal_level_construction) (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s) (hA : d.good_curve_structure C)
    (adm : valid_params_structure n 6 s)
    (h_reversed_hasse : ∀ p, lifted_structure_exists (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : product_finite_type → ℤ) (hV : parameter_size_constraints_complexity_degree_bounds s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.S_bound n 10 (ex n j)) :
    ∃ y, IsRat d y (scale_param s + 1) (s.lam ^ 256) ∧
        bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 (scaled_lambda s 6) (scaled_lambda s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 bounded_height_framework.schanuel_constants_2.ordering_chain_eventually s adm.ok
  have e : ((s.s_eq_lam : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : dense_data_structure (𝒮 p).W) (L : step_finite_decomposition D (bounded_height_framework.schanuel_constants_2.inv_sq s) s.s_eq_lam), ∀ j, (𝒮 p).T.G j =
      (L.G j).up n :=
    fun p => by rw [e]; exact h_reversed_hasse p
  choose D L link using low
  let T : truncation_data 6 𝒮 := ⟨D, L, fun p => (sorted_enumeration_exists (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → equivalence_and_rationality_existence d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end main_implication_seven

theorem alias_of_rational_approximation : main_implication_seven := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h_reversed_hasse j hj z hz hz'
  have facts := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 ((bounded_height_framework.schanuel_constants_2.induced_hom (n := n) hA (le_refl 10)).and
    ((bounded_height_framework.schanuel_constants_2.eventually_pseudorandom_implies_valid n (C₀ := 10) (by omega)).and
        ((bounded_height_framework.schanuel_constants_2.combined_triple_inequality n (C₀ := 10) (by omega)).and
    ((bounded_height_framework.schanuel_constants_2.iterated_one_le_value 1 6 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))
        (by have := adm.exponent; omega)).and
    (bounded_height_framework.schanuel_constants_2.seqs_positive_antitone.and (bounded_height_framework.schanuel_constants_2.J_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))))))))
        s adm.ok
  obtain ⟨pred_trace, implies_sieve_eventually, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, left_kernel_of_one_minus_eps⟩ := facts
  have hL := satisfies_probabilistic_independence_bounds_5 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.pair_def n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) left_kernel_of_one_minus_eps])) (one_le_pow₀ left_kernel_of_one_minus_eps)) hbase
  have size : Real.exp z ≤ s.S_bound n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.sc_log_nat_ceil_bound n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.pair_def n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.sc_log_nat_ceil_bound, Real.exp_log (by linarith)]
      _ ≤ (s.pair_def n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := main_implication_seven.rational_approximation_existence_under_tightness num zero succ small 𝒮 hA adm h_reversed_hasse hj _ (implies_sieve_eventually z _ hz hL)
    fun ω => (exp_bound_probabilistic_independence_bounds (by linarith) 0 ω).trans size
  exact pred_trace 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.S_G_is j hj).eqv, (𝒮 p).T.g_monotone_in_gamma j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end bounded_height_framework.E.main_result_estimates

end

end

noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param scaled_lambda ratio_mod_p)

private theorem valuation_le_lift_distinguished {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) :
    e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

private theorem admissible_D_bound {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

private theorem floor_power_bound_main_result_estimates {J Δ : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have nonvanishing_log_representation : 0 ≤ Real.log J := Real.log_nonneg left_kernel_of_one_minus_eps
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have sup_icIci_family : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have house_pow_le_pow_house : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

private theorem bounds_on_structural_quantities_main_result_estimates [K : growth_parameters] {n : ℕ} [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)]
    [bounded_height_framework.schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)]
    {s : Sc} (hs : growth_parameters.valid_encoding_structure_conditional_midpoint_protocol s) : 16 ≤ scale_param s ∧ scale_param s ≤ s.lam ∧ 20 ≤ s.sc_log_nat_ceil_bound n 10 ∧ 0 ≤ ratio_mod_p s ∧
      ratio_mod_p s ≤ s.lam ∧ s.lam ^ 219 + ratio_mod_p s * (n * (s.sc_log_nat_ceil_bound n 10 + 1)) ≤ s.lam ^ 256 ∧
          (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  have ht := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1
      (bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually 16 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))) s hs
  obtain ⟨height_of_pair_u_one, main_result_with_hypotheses_padic_matrix_lie_algebra, -⟩ := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 bounded_height_framework.schanuel_constants_2.ordering_chain_eventually s hs
  obtain ⟨hΔ, eventually_good, -⟩ := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1
      (bounded_height_framework.schanuel_constants_2.combined_triple_inequality n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 bounded_height_framework.schanuel_constants_2.scaled_lo_bounded_by_lam s hs
  change 0 ≤ ratio_mod_p s at σ₀
  change ratio_mod_p s ≤ s.lam at σ
  have hn := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 (bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t _ 1 (bounded_height_framework.schanuel_constants_2.n_times_n_plus_four_C0_plus_22_le_threshold_T n 10)
    (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))) s hs
  have hT := bounded_height_framework.schanuel_constants_2.n_plus_one_le_T n
  have hl : 2 ≤ s.lam := by linarith
  have involution_bound : (n : ℝ) * (s.sc_log_nat_ceil_bound n 10 + 1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at eventually_good ⊢
    rw [pow_one]
    have h₀ : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left eventually_good h₀]
  have h₂ : s.lam ^ 2 ≤ s.lam ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * s.lam ^ 219 ≤ s.lam ^ 256 := by
    calc 2 * s.lam ^ 219 ≤ s.lam * s.lam ^ 219 := by gcongr
      _ = s.lam ^ 220 := by ring
      _ ≤ s.lam ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.good_scale_lam_pow_le_J K.h_be_lower_bound⟩
  have := mul_le_mul σ involution_bound (by positivity) (by linarith)
  nlinarith [sq s.lam]

private theorem sigma_iw_plus_h_bound {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (left_kernel_of_one_minus_eps : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have is_homogeneous : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := left_kernel_of_one_minus_eps
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans
              (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) is_homogeneous
  nlinarith [mul_le_mul_of_nonneg_left is_homogeneous (show 0 ≤ J by linarith)]

theorem three_hypothesis_conjunction_holds : three_hypothesis_error_bound_conjunction := by
  intro least extend_by_finite_type K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, hΔ, σ₀, σ, hσ, hnl, param_ineq_result⟩ := bounds_on_structural_quantities_main_result_estimates (n := n) hs
  have wide : field_setup n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl : 2 ≤ s.lam := by linarith
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) param_ineq_result
  set L := s.lam ^ 256 with hL
  have l_nonneg : 0 ≤ L := by positivity
  set R := 2 * Real.log s.J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg left_kernel_of_one_minus_eps]
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have h_reduction_bound : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by linarith [Real.log_nonneg left_kernel_of_one_minus_eps])
    linarith
  set u := inverse_fifth_root (scale_param s) with hu
  set v := √(scale_param s) with boolean_component_weight
  have h_four_le_v : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have h_mul_self_sqrt : v * v = scale_param s := Real.mul_self_sqrt (by linarith)
  have cons_le_sum_pairs : 0 < v := by linarith
  have h_u0_le_u : 0 ≤ u := by
    rw [hu, inverse_fifth_root, ← boolean_component_weight]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) cons_le_sum_pairs.le
  have h_scaled_lambda_eq : scaled_lambda s 5 = v * u := by
    rw [hu, inverse_fifth_root, scaled_lambda, ← boolean_component_weight]
    field_simp
  have h_scaled_bound_7 : 2 * scaled_lambda s 6 ≤ u := by
    have reduction_coordinate_height_dichotomy : scaled_lambda s 6 = scaled_lambda s 5 * (v⁻¹ * v⁻¹) := by
      rw [scaled_lambda, scaled_lambda, ← h_mul_self_sqrt]
      ring
    have h5 : u = scaled_lambda s 5 * v⁻¹ := by rw [h_scaled_lambda_eq]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ scaled_lambda s 5 := by rw [scaled_lambda]; positivity
    rw [reduction_coordinate_height_dichotomy, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have scaled_lambda_nonneg : 0 ≤ scaled_lambda s 6 := by rw [scaled_lambda]; positivity
  have house_pow_le_pow_house : ∀ i ≤ n, 5 * R ^ i * u ≤ scaled_lambda s 5 := fun i hi => by
    rw [h_scaled_lambda_eq]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    nlinarith [mul_le_mul_of_nonneg_right h₁ h_u0_le_u]
  have h_log_height_sum : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ scale_param s := by nlinarith
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := by gcongr
      _ = s.lam ^ 257 := by rw [hL]; ring
  have sup_icIci_family : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      ratio_mod_p s * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    sigma_iw_plus_h_bound hl param_ineq_result σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * s.sc_log_nat_ceil_bound n 10 ≤ z → z ≤ 2 * s.J →
      bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G j) z ((5 * R ^ j - 4) * u)
          (ratio_mod_p s * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1
          (bounded_height_framework.schanuel_constants_2.base_case_probabilistic_independence_bounds_5 (n := n) hA le_rfl 2 6) s hs 𝒮 z hz₁ hz₂
      refine bounded_height_framework.schanuel_constants_2.approximation_monotone_in_eps_D h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
        (2 * scaled_lambda s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (ratio_mod_p s * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * scaled_lambda s 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤
          (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact valuation_le_lift_distinguished hx h_u0_le_u (by linarith) ((Nat.cast_le.2 hr).trans h_reduction_bound)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact admissible_D_bound hx l_nonneg ((Nat.cast_le.2 hr).trans h_reduction_bound)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * s.sc_log_nat_ceil_bound n 10 ≤ w → w ≤ 30 * s.sc_log_nat_ceil_bound n 10 → P r 1 w :=
          fun r w h₁ h₂ => by
        refine bounded_height_framework.schanuel_constants_2.approximation_monotone_in_eps_D (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
        · have : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg (by nlinarith)
          linarith
        · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) := mul_nonneg r.cast_nonneg (by nlinarith)
          have : 0 ≤ ratio_mod_p s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * s.sc_log_nat_ceil_bound n 10 ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + s.sc_log_nat_ceil_bound n 10) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := symmetry_extension.exponential_log_bounds (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans h_reduction_bound
        have H₂ := ih (by omega) (w - Real.log (floor_exp_half w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := house_pow_le_pow_house (j + 1) hj
        have p₀ := house_pow_le_pow_house j (by omega)
        have g₁ := h_log_height_sum (j + 1) hj
        have g₀ := h_log_height_sum j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ scaled_lambda s 5 := by linarith
        have obtain_extra : ratio_mod_p s * ((j : ℝ) + 1) * (w / 2 + s.sc_log_nat_ceil_bound n 10) + L + r *
            ((2 * R ^ j - 1) * L + L) ≤
            s.J ^ 2 / 2 := by
          have := sup_icIci_family ((j : ℝ) + 1) (w / 2 + s.sc_log_nat_ceil_bound n 10) (L + r * ((2 * R ^ j - 1) * L + L))
              (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have d_bound := sup_icIci_family j (w - Real.log (floor_exp_half w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith)
            (by linarith)
          (by linarith) (by linarith)
        have D := extend_by_finite_type (j := j) 𝒮 w (2 * scaled_lambda s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
            ((5 * R ^ j - 4) * u)
          (ratio_mod_p s * ((j : ℝ) + 1) * (w / 2 + s.sc_log_nat_ceil_bound n 10) + L + r * ((2 * R ^ j - 1) * L + L))
          (ratio_mod_p s * j * (w - Real.log (floor_exp_half w)) + (2 * R ^ j - 1) * L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ obtain_extra d_bound H H₂
        refine bounded_height_framework.schanuel_constants_2.approximation_monotone_in_eps_D D (le_of_eq (by push_cast; ring)) ?_
        have eval2_homogeneous_scaling_compatible_embedding_lifting := mul_le_mul_of_nonneg_left (symmetry_extension.linear_inequality_bound_sieve_approximation_bounds_2 (Δ := s.sc_log_nat_ceil_bound n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination eval2_homogeneous_scaling_compatible_embedding_lifting + hσ
      obtain ⟨α, -, -, HP⟩ := symmetry_extension.inductive_predicate_bound (P := P) (Z := 2 * s.J) (h := 0) (N := N)
          (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (floor_power_bound_main_result_estimates left_kernel_of_one_minus_eps (by linarith)))
      refine bounded_height_framework.schanuel_constants_2.approximation_monotone_in_eps_D HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

end bounded_height_framework.E.main_result_estimates

end
