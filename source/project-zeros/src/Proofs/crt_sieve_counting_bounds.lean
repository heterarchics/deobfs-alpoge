module

public import Proofs.lwe_rounding_error
public import Proofs.empty_placeholder
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.independence_measure_action
public import Proofs.measurable_independence_transfer
public import Proofs.equidistribution_height_bound
public import Proofs.zmod_equidistribution
public import Proofs.distance_weight_triangle_bounds
public import Proofs.entropy_distance_bounds
public import Proofs.weighted_integral_cone
public import Proofs.equidistribution_density
public import Proofs.sieve_weighted_measure
public import Proofs.transport_shift_bounds
public import Proofs.zmod_lift_independence
public import Proofs.error_amplification_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_surjectivity_counting_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

private theorem bound_crt_surjectivity_counting_bounds_2 {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 * (T ^ 4)⁻¹) :
    entropy_growth_bound x T ≤ 3 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have cumulative_implication : 4 * (T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 4]
  have hb := binary_entropy_sqrt_bound h0 (hx.trans cumulative_implication)
  have hsx : √x ≤ 2 / T ^ 2 := by
    calc √x ≤ √(4 * (T ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = 2 / T ^ 2 := by
        rw [show 4 * (T ^ 4)⁻¹ = (2 / T ^ 2) ^ 2 by field_simp; ring]
        exact Real.sqrt_sq (by positivity)
  have h_prod_ne_zero : x * T ≤ 3 / T ^ 2 := by
    calc x * T ≤ 4 * (T ^ 4)⁻¹ * T := mul_le_mul_of_nonneg_right hx valuation_subring_integral.le
      _ = 4 / T ^ 3 := by field_simp
      _ ≤ 3 / T ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos valuation_subring_integral 2]
  unfold entropy_growth_bound
  calc √(Real.binEntropy x + x * T) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 6 / T ^ 2 + 3 / T ^ 2 := by field_simp; ring
        rw [this]
        have : 3 * √x ≤ 6 / T ^ 2 := by
          calc 3 * √x ≤ 3 * (2 / T ^ 2) := by gcongr
            _ = 6 / T ^ 2 := by ring
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

private theorem bound_crt_surjectivity_counting_bounds_3 {τ S T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 2 * (T ^ 3)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ T) : sqrt_three_tau_power_plus_tau_h τ S ≤ 3 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have im_lower_bound_relaxation : τ ^ ((3 : ℝ) / 4) ≤ 2 / T ^ 2 := by
    have hp : (τ ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = τ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    have cube_leq_square : τ ^ (3 : ℕ) ≤ (2 / T ^ 2) ^ (4 : ℕ) := by
      calc τ ^ (3 : ℕ) ≤ (2 * (T ^ 3)⁻¹) ^ (3 : ℕ) := pow_le_pow_left₀ h0 hτ 3
        _ = 8 / T ^ 9 := by field_simp; ring
        _ ≤ 16 / T ^ 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0:ℝ) < T ^ 8 := by positivity
          nlinarith
        _ = (2 / T ^ 2) ^ (4 : ℕ) := by field_simp; ring
    rw [← hp] at cube_leq_square
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 cube_leq_square
  have h_tau_in_s : τ * S ≤ 2 / T ^ 2 := by
    calc τ * S ≤ 2 * (T ^ 3)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = 2 / T ^ 2 := by field_simp
  unfold sqrt_three_tau_power_plus_tau_h
  calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 9 / T ^ 2 := by ring
        rw [this]
        have : (0:ℝ) ≤ 1 / T ^ 2 := by positivity
        have opaque_ten_hypothesis_implication_chain : 3 * (2 / T ^ 2) + 2 / T ^ 2 = 8 / T ^ 2 := by ring
        have bilinear_vanishing_main_implication : 8 / T ^ 2 ≤ 9 / T ^ 2 := by gcongr; norm_num
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

theorem sum_of_ratios_bound (hT : sieve_condition sc) {M : ℝ} (omega1_relation : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) {τ S : ℝ}
    (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ 2 * M * (sc.T ^ 4)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    M * (70 * sc.e + 40 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) +
      2 * (M * (50 * sc.e + 4 * entropy_growth_bound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) + M * sc.T ^ (-10 : ℝ) +
      100 * M * √sc.T * sqrt_three_tau_power_plus_tau_h τ S ≤ sieve_decay_power sc 1 * √M := by
  set T := sc.T with ht_def
  have h_sc_lower_bound : 100 ≤ T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have he0 := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / T := sc.linear_log_cubic_bound
  have tau_positive := sc.tau_positive_2
  have h_tendsto_5 : sc.τ ≤ (T ^ 4)⁻¹ / 2 := by
    have h1 : sc.e ≤ 1 / 100 := he1.trans (by rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith)
    have h4 : sc.e ^ 4 ≤ 1 / 2 := by
      have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le h1 4
      linarith [show ((1:ℝ) / 100) ^ 4 ≤ 1 / 2 by norm_num]
    calc sc.τ ≤ (sc.e / T) ^ 4 := sc.tau_le_bound_2
      _ = sc.e ^ 4 * (T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ ≤ 1 / 2 * (T ^ 4)⁻¹ := by gcongr
      _ = (T ^ 4)⁻¹ / 2 := by ring
  have t_plus_s1_ne : (T ^ 10)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
  have spectrum_map_composition_2 : entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 3 / T :=
    bound_crt_surjectivity_counting_bounds_2 h_sc_lower_bound (by positivity) (by linarith)
  have zmod_two_2 : entropy_growth_bound (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 3 / T :=
    bound_crt_surjectivity_counting_bounds_2 h_sc_lower_bound (by positivity) (by linarith)
  have inv_pow_le_inv : T ^ (-10 : ℝ) ≤ 1 / T := by
    calc T ^ (-10 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have h_le_submodule : M ≤ T := hM.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one T)
  have cube_leq_square : τ ≤ 2 * (T ^ 3)⁻¹ := by
    calc τ ≤ 2 * M * (T ^ 4)⁻¹ := hτ
      _ ≤ 2 * T * (T ^ 4)⁻¹ := by gcongr
      _ = 2 * (T ^ 3)⁻¹ := by field_simp
  have hK : sqrt_three_tau_power_plus_tau_h τ S ≤ 3 / T := bound_crt_surjectivity_counting_bounds_3 h_sc_lower_bound g_nonzero_tau cube_leq_square hS0 hS
  set r := √T with h_def_3
  have hr0 : 0 < r := Real.sqrt_pos.2 valuation_subring_integral
  have h_r_le_r_prime : r * r = T := Real.mul_self_sqrt valuation_subring_integral.le
  have hr1 : 1 ≤ r := by
    rw [h_def_3, show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt analytic_approx
  have hsum : M * (70 * sc.e + 40 * entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) +
      2 * (M * (50 * sc.e + 4 * entropy_growth_bound (2 * (T ^ 4)⁻¹ + sc.τ) T)) + M * T ^ (-10 : ℝ) +
      100 * M * r * sqrt_three_tau_power_plus_tau_h τ S ≤ 615 * M / r := by
    have a1 : M * (70 * sc.e + 40 * entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) ≤ M * (190 / T) := by
      apply mul_le_mul_of_nonneg_left _ omega1_relation
      have : 70 * sc.e ≤ 70 / T := by
        calc 70 * sc.e ≤ 70 * (1 / T) := by gcongr
          _ = 70 / T := by ring
      have : 40 * entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 120 / T := by
        calc 40 * entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 40 * (3 / T) := by gcongr
          _ = 120 / T := by ring
      have : (190 : ℝ) / T = 70 / T + 120 / T := by ring
      linarith
    have a2 : 2 * (M * (50 * sc.e + 4 * entropy_growth_bound (2 * (T ^ 4)⁻¹ + sc.τ) T)) ≤ M * (124 / T) := by
      have : 50 * sc.e + 4 * entropy_growth_bound (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 62 / T := by
        have choice_2_aI1_n1_le_k0_2T : 50 * sc.e ≤ 50 * (1 / T) := by gcongr
        have choice_a_n1_bound : 4 * entropy_growth_bound (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 4 * (3 / T) := by gcongr
        have : (62 : ℝ) / T = 50 * (1 / T) + 4 * (3 / T) := by ring
        linarith
      have := mul_le_mul_of_nonneg_left this omega1_relation
      have e : M * (124 / T) = 2 * (M * (62 / T)) := by ring
      linarith
    have a3 : M * T ^ (-10 : ℝ) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left inv_pow_le_inv omega1_relation
    have a_le_t_minus_invR_times_J_with_Q : 100 * M * r * sqrt_three_tau_power_plus_tau_h τ S ≤ 100 * M * r * (3 / T) := by
      apply mul_le_mul_of_nonneg_left hK; positivity
    have hT' : T = r * r := h_r_le_r_prime.symm
    have c1 : M * (190 / T) + M * (124 / T) + M * (1 / T) = 315 * M / r * (1 / r) := by
      rw [hT']; field_simp; ring
    have c2 : 100 * M * r * (3 / T) = 300 * M / r := by rw [hT']; field_simp; ring
    have matrix_divisibility_implies_subspace_preservation : 315 * M / r * (1 / r) ≤ 315 * M / r := by
      have : 0 ≤ 315 * M / r := by positivity
      have : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr1
      nlinarith
    have four_element_fin_vector : (615 : ℝ) * M / r = 315 * M / r + 300 * M / r := by ring
    linarith
  refine hsum.trans ?_
  have hm0 : 0 ≤ √M := Real.sqrt_nonneg M
  have hm : √M ≤ T ^ (1 / 2000 : ℝ) := by
    calc √M ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h_t_lower_bound_9 : (615 : ℝ) ≤ T ^ (997 / 6000 : ℝ) := by
    have h_det_norm_lower_bound : (615 : ℝ) ^ 7 ≤ T := by
      have h_pow_le_pow_48 : (615 : ℝ) ^ 7 ≤ 10 ^ 20 := by norm_num
      have h_pow_le_22 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h_pow_le_pow_48.trans (h_pow_le_22.trans hT.1)
    calc (615 : ℝ) = ((615 : ℝ) ^ 7) ^ ((7 : ℕ)⁻¹ : ℝ) := by
          rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
      _ ≤ T ^ ((7 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) h_det_norm_lower_bound (by positivity)
      _ ≤ T ^ (997 / 6000 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have v_le_bound_expr : 615 * √M ≤ T ^ (-(1 / 3) : ℝ) * r := by
    have hr' : r = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
    have pow_k_eq_16 : T ^ (-(1 / 3) : ℝ) * r = T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by
      rw [hr', ← Real.rpow_add valuation_subring_integral, ← Real.rpow_add valuation_subring_integral]; norm_num
    rw [pow_k_eq_16]
    calc 615 * √M ≤ 615 * T ^ (1 / 2000 : ℝ) := by gcongr
      _ = T ^ (1 / 2000 : ℝ) * 615 := by ring
      _ ≤ T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by gcongr
  have h_sum_bound_3 : sieve_decay_power sc 1 = T ^ (-(1 / 3) : ℝ) := by
    unfold sieve_decay_power; rw [pow_one]
  rw [h_sum_bound_3]
  have m_le_threshold : M = √M * √M := (Real.mul_self_sqrt omega1_relation).symm
  calc 615 * M / r = (615 * √M) * √M / r := by rw [mul_assoc 615 (√M) (√M), ← m_le_threshold]
    _ ≤ (T ^ (-(1 / 3) : ℝ) * r) * √M / r := by gcongr
    _ = T ^ (-(1 / 3) : ℝ) * √M := by field_simp




private theorem foldr_dist_triangle {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

private theorem finset_sum_dist_triangle {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact foldr_dist_triangle _ _ _

private theorem card_disagreement_monotone {m : ℕ} (X X' : product_finite_type → ZMod m) :
    probability_x (fun ω => lift_vec_to_O X ω ≠ lift_vec_to_O X' ω) ≤ probability_x (fun ω => X ω ≠ X' ω) :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun ω h heq => h (by unfold lift_vec_to_O; rw [heq])

private theorem error_term_bound_crt_surjectivity_counting_bounds (hT : sieve_condition sc) {τ S : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 4) (hS : 0 ≤ S) :
    20 * sc.e + 20 * entropy_growth_bound (2 * τ + 2 * sc.τ) sc.T ≤ sc.T ^ (-10 : ℝ) + 100 * √sc.T * sqrt_three_tau_power_plus_tau_h τ S := by
  have root_le_t : (1000 : ℝ) ≤ sc.T := le_trans (by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have t_plus_s1_ne : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  set u : ℝ := (sc.T ^ 10)⁻¹ with h_u_exists_2
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := by
    rw [h_u_exists_2, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hu : sc.T ^ (-10 : ℝ) = u := by
    rw [Real.rpow_neg valuation_subring_integral.le]; norm_cast
  have he : sc.e ≤ u ^ 2 := by
    have h := hT.2.2
    rw [Real.rpow_neg valuation_subring_integral.le] at h
    have : sc.T ^ (20 : ℝ) = (sc.T ^ 10) ^ 2 := by
      rw [← pow_mul]; norm_cast
    rw [this, ← inv_pow] at h
    exact h
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have hs0 : 0 < sc.τ := sc.tau_positive_2
  have orthogonal_bracket_yields_scalar : sc.τ ≤ sc.e ^ 4 := by
    refine sc.tau_le_bound_2.trans (pow_le_pow_left₀ (by positivity) ?_ 4)
    exact div_le_self he0.le (by linarith)
  have h_mul_le_26 : sc.τ * sc.T ≤ sc.e ^ 4 := by
    have h1 := sc.tau_le_bound_2
    have h2 : (sc.e / sc.T) ^ 4 * sc.T ≤ sc.e ^ 4 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : sc.T ≤ sc.T ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith [pow_pos he0 4]
    nlinarith
  have h_nonneg_expression : 0 ≤ 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by positivity
  rw [hu]
  by_cases h_tendsto_5 : τ ≤ sc.τ
  · have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have hx : 2 * τ + 2 * sc.τ ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith
    have h_succ_bound : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx12 : 2 * τ + 2 * sc.τ ≤ 1 / 2 := by nlinarith [pow_pos hu0 2]
    have hb := additive_combinatorics_sieve.binary_entropy_sqrt_bound             hx0 hx12
    have hsq : √(2 * τ + 2 * sc.τ) ≤ 2 * u ^ 4 := by
      rw [show 2 * u ^ 4 = √((2 * u ^ 4) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h_prod_ne_zero : (2 * τ + 2 * sc.τ) * sc.T ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith [mul_le_mul_of_nonneg_right h_tendsto_5 valuation_subring_integral.le]
    have hf : entropy_growth_bound (2 * τ + 2 * sc.τ) sc.T ≤ u / 40 := by
      unfold entropy_growth_bound
      rw [show u / 40 = √((u / 40) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      have h4 : u ^ 8 ≤ u ^ 4 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      have h42 : u ^ 4 ≤ u ^ 2 / 16000 := by
        have : u ^ 2 ≤ 1 / 16000 := by nlinarith
        nlinarith [pow_pos hu0 2]
      nlinarith
    have hk : 0 ≤ 100 * √sc.T * sqrt_three_tau_power_plus_tau_h τ S := by unfold sqrt_three_tau_power_plus_tau_h; positivity
    nlinarith [mul_le_mul_of_nonneg_right hu1 hu0.le]
  · replace h_tendsto_5 := not_le.1 h_tendsto_5
    have tau_norm_pos : 0 < τ := lt_trans hs0 h_tendsto_5
    have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have h_x_le_shift : 2 * τ + 2 * sc.τ ≤ 4 * τ := by linarith
    have hx1 : 2 * τ + 2 * sc.τ ≤ 1 := by linarith
    have hb := additive_combinatorics_sieve.binomial_entropy_power_bound hx0 hx1
    have hr1 : (2 * τ + 2 * sc.τ) ^ ((3 : ℝ) / 4) ≤ 4 * τ ^ ((3 : ℝ) / 4) := by
      refine (Real.rpow_le_rpow hx0 h_x_le_shift (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) h0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      simpa using this
    have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
      have := Real.rpow_le_rpow_of_exponent_ge tau_norm_pos (by linarith : τ ≤ 1) (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
      simpa using this
    have hf : entropy_growth_bound (2 * τ + 2 * sc.τ) sc.T ≤ 5 * √sc.T * sqrt_three_tau_power_plus_tau_h τ S := by
      unfold entropy_growth_bound sqrt_three_tau_power_plus_tau_h
      have heq : √(25 * sc.T * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) =
          5 * √sc.T * √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← heq]
      refine Real.sqrt_le_sqrt ?_
      have hrp : 0 ≤ τ ^ ((3 : ℝ) / 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hr valuation_subring_integral.le, mul_nonneg h0 hS, mul_nonneg valuation_subring_integral.le (mul_nonneg h0 hS)]
    have h_ring_eq : 20 * sc.e ≤ u := by nlinarith
    linarith

theorem sieve_bound_with_log_sum (hT : sieve_condition sc) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (pair_second_component : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (a α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) :
    valuation_ordering_property (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) S (100 * Fintype.card σ * √sc.T)
      (Fintype.card σ * sc.T ^ (-10 : ℝ)) := by
  intro X X' hX hX' τ g_nonzero_tau hτ1 hpr
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have omega1_relation : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_mul_le_26 : 1 ≤ √sc.T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt analytic_approx
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h τ S := Real.sqrt_nonneg _
  have h_cd_positive : 0 ≤ sc.T ^ (-10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have height_product_bound_height_invariance_and_dependence : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X') ≤
      ∑ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) :=
    finset_sum_dist_triangle _ _ _
  by_cases hτ : τ ≤ 1 / 4
  · obtain ⟨h_det_unit, -⟩ := (indep_pi_iff (E := fun α ω => X ω α)).1 hX
    obtain ⟨h_comp_data, -⟩ := (indep_pi_iff (E := fun α ω => X' ω α)).1 hX'
    have almost_everywhere_combined_bound : ∀ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) ≤
        20 * sc.e + 20 * entropy_growth_bound (2 * τ + 2 * sc.τ) sc.T := fun α =>
      main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w (J₀ α) (J₀ α) (h_det_unit α) (h_comp_data α) hτ
        ((card_disagreement_monotone _ _).trans ((entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun ω h heq => h (congrFun heq α)).trans hpr))
    calc _ ≤ _ := height_product_bound_height_invariance_and_dependence
      _ ≤ ∑ _α : σ, (20 * sc.e + 20 * entropy_growth_bound (2 * τ + 2 * sc.τ) sc.T) := Finset.sum_le_sum fun α _ => almost_everywhere_combined_bound α
      _ = Fintype.card σ * (20 * sc.e + 20 * entropy_growth_bound (2 * τ + 2 * sc.τ) sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) + 100 * √sc.T * sqrt_three_tau_power_plus_tau_h τ S) :=
        mul_le_mul_of_nonneg_left (error_term_bound_crt_surjectivity_counting_bounds hT g_nonzero_tau hτ hS0) omega1_relation
      _ = _ := by ring
  · replace hτ := not_le.1 hτ
    by_cases hM : Fintype.card σ = 0
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 hM
      refine height_product_bound_height_invariance_and_dependence.trans ?_
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
      have infimum_related_value := product_equidistribution_bound hT hσ pair_second_component J₀ hS X X' hX hX' τ g_nonzero_tau hτ1 hpr
      have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow_of_exponent_ge (by linarith : (0 : ℝ) < τ) hτ1
          (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
        simpa using this
      have hk : 1 / 2 ≤ sqrt_three_tau_power_plus_tau_h τ S := by
        unfold sqrt_three_tau_power_plus_tau_h
        rw [show (1 / 2 : ℝ) = √(1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg g_nonzero_tau hS0])
      have he1 : sieve_decay_power sc 1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
      have he0 : 0 ≤ sieve_decay_power sc 1 := Real.rpow_nonneg (by linarith) _
      have b_mem_m : √(Fintype.card σ : ℝ) ≤ Fintype.card σ := by
        rw [Real.sqrt_le_left omega1_relation]; nlinarith
      have h_sqrt_nonneg_10 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
      refine infimum_related_value.trans ?_
      have h1 : sieve_decay_power sc 1 * √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (mul_le_of_le_one_left h_sqrt_nonneg_10 he1).trans b_mem_m
      nlinarith [mul_le_mul_of_nonneg_left h_mul_le_26 (mul_nonneg omega1_relation transition_matrix_existence), mul_nonneg omega1_relation h_cd_positive]


end spectral_character_approximation.crt_surjectivity_counting_bounds
