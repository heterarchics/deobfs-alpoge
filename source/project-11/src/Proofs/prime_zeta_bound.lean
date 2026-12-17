import Proofs.diophantine_sieve_construction_2
import Proofs.weighted_comb_inequality
import Proofs.approximation_exponent_algebra

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_sieve_construction.flat_approximation_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

private theorem prime_near_ten_power_bound {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

private theorem sandwich_inequality_with_parameters (n k t J lam L sum_lo_sq_times card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (left_kernel_of_one_minus_eps : 20 ≤ J)
    (h_t_pow_le_j : t ^ 7 ≤ J) (hL : 0 ≤ L) (h_lower_endpoint_bound : L ≤ lam)
    (h_comp_cond : |sum_lo_sq_times - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (transition_matrix_existence : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * sum_lo_sq_times) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * sum_lo_sq_times) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have eisenstein_lambert_series : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have eta_pos : 0 ≤ t⁻¹ ^ 2 := by positivity
  have h_eta_ne_one : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL h_lower_endpoint_bound 2
  rw [abs_le] at h_comp_cond
  have t_inv_sq_le : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right h_eta_ne_one (sq_nonneg L)
  have threshold_value_diophantine_approximation_bounds_3 : 0 ≤ sum_lo_sq_times := by nlinarith [sq_nonneg L]
  have h_entropy_bound_6 : sum_lo_sq_times ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have schwarz_form_and_metric_smoothness : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have spectrum_map_comp : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) spectrum_map_comp 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with q_zero_eq
  have vandermonde_and_nonvanishing : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX schwarz_form_and_metric_smoothness (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have h_j_power_bound : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) left_kernel_of_one_minus_eps 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have eval_rename_sum_inr_eq_aeval_map : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right h_t_pow_le_j (sq_nonneg J)
      nlinarith
    have bounded_rational_projection_from_linear_map : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have polynomial_coefficients_and_size : 0 ≤ n * lam ^ 2 := by positivity
  have h_expr_eq : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [q_zero_eq]; ring
  have polynomial_decomposition_bounded_height_finiteness : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have iterated_tower_bounds : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left polynomial_decomposition_bounded_height_finiteness polynomial_coefficients_and_size
  have T1 : t⁻¹ ^ 2 * (n * sum_lo_sq_times) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_entropy_bound_6 hn) eta_pos
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have coeff_ratio_nonneg : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg polynomial_coefficients_and_size (div_nonneg vandermonde_and_nonvanishing P0.le)
  rw [h_expr_eq]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * sum_lo_sq_times) := mul_nonneg eta_pos (mul_nonneg hn threshold_value_diophantine_approximation_bounds_3)
    linarith
  · linarith

theorem alias_main_result_zeta_bound : hypothesis_implies_zeta_bound_diophantine_sieve_construction_3 := by
  intro twisted_period_cond A d n W
  have hB := W.h_growth_conditions
  have hT := W.good_set_exists
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ W.J := by linarith [hB.j_lower_bound_2]
  have hη := inv_sq_bounds hT.cubic_growth_dominance
  obtain ⟨𝒥, jacket_instance, -⟩ := hT.construct_jacket_instance
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ probabilistic_independence_bounds.hi_embedding (inv_sq W.t) x ≤ ((nat_ceil_pow W.b W.t : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast le_nat_ceil_pow)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k kernel_nonzero ha hk
    obtain ⟨hc, h1, h2⟩ := prime_near_ten_power_bound left_kernel_of_one_minus_eps hP
    obtain ⟨h_c0_le_n, hζ⟩ := jacket_instance P h1 h2
    have build_W_prime_M_F_from_E : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := twisted_period_cond kernel_nonzero a ha k (P : ℕ) (A.res P) (inv_sq W.t) W.Λ (𝒥 P h1 h2) ((nat_ceil_pow W.b W.t : ℕ) : ℝ) h_c0_le_n hη.1 hη.2
      hl build_W_prime_M_F_from_E
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.j_lower_bound_2; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 := by positivity
    have log_height_division_bound : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.error_bound_expression_sieve_inequality_chain_bounds k (∑ q, (a q : ℝ)) = inv_sq W.t * (n * sum_lo_sq_times W.t W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl log_height_division_bound) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ W.t := hB.growth_bound.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have t_lower_bound_2 : (20 : ℝ) ≤ W.t := by linarith
    have h_t_pow_le_j : W.t ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.b_lower_bound; omega)) hB.h_growth_bound_4
    have hL : 0 < W.t ^ W.b := by positivity
    have hsq := second_moment_approximation (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * W.t ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := sandwich_inequality_with_parameters n k W.t W.J ((nat_ceil_pow W.b W.t : ℕ) : ℝ) (W.t ^ W.b) (sum_lo_sq_times W.t W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) t_lower_bound_2 hB.j_lower_bound_2 h_t_pow_le_j hL.le le_nat_ceil_pow hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end bounded_height_framework.E.diophantine_sieve_construction.flat_approximation_data
