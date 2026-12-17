import Proofs.siegel_lemma_data_setup
import Proofs.prime_count_lower_bound
import Proofs.diophantine_approximation_4
import Proofs.sieve_inequality_implication
import Proofs.scale_bound_inequality
import Proofs.pseudorandom_generator_props

noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

def witness_existence_from_size_bound : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : witness_data_multivariate_polynomial_homogeneous d n)
  (𝔖 : Finset ℝ), (∀ z ∈ 𝔖, W.witness_log_scale ^ 2 ≤ z ∧ z ≤ 2 * W.scale) →
  100 * (n : ℝ) * 𝔖.card ≤ W.witness_log_scale ^ 3 →
  ∃ S : siegel_lemma_data_multivariate_polynomial_homogeneous d n, structure_main_hypotheses_multivariate_polynomial_homogeneous S W.witness_degree W.scale W.witness_log_scale ∧ S.sizes = 𝔖 ∧
    S.degree_bound_formula_smooth_frame_approximation_height_bounds = W.degree_bound_formula_smooth_frame_approximation_height_bounds ∧ S.construct_jacket_instance = W.construct_jacket_instance ∧ S.greedy_basis_prop = W.greedy_basis_prop

def main_hypothesis_chain_multivariate_polynomial_homogeneous : Prop := prime_interval_existence_prop → diophantine_approximation_refined → conclusion_prop →
  pseudorandom_generator_properties → scale_bound_property → witness_existence_from_size_bound

private theorem polynomial_inequality_t_X_Y_J_L {t X Y J c L : ℝ} (ht : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (log_height_nonneg_2 : 0 ≤ Y)
    (hY : Y ≤ J) (left_kernel_of_one_minus_eps : 8 * t ^ 31 ≤ J) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have h_log_height_nonneg_3 : 0 ≤ X := le_trans (by positivity) hX
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) left_kernel_of_one_minus_eps
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY log_height_nonneg_2 (by linarith)
  have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
    have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith [show t ^ 2 * t ^ 29 = t ^ 31 by ring]
  have h3 : X ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h_log_height_nonneg_3 hL 2
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) * t ^ 17
        = X * (2 * t ^ 19 * Y) + X ^ 2 * (4 * c * t ^ 29) := by ring
    _ ≤ X * (X / 2 * J) + X ^ 2 * (J / 2) := by gcongr
    _ = X ^ 2 * J := by ring
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right h3 j_squared_eq_neg_one

private theorem exponential_inequality_t_k_L {t L : ℝ} {k : ℕ} (ht : 20 ≤ t) (hk : 15 ≤ k)
    (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  have reduction_coordinate_height_dichotomy : 6 * t ^ 2 ≤ t ^ k := by nlinarith [show t ^ 3 = t * t ^ 2 by ring, sq_nonneg t]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ 4 * t ^ 2 * t ^ k + t ^ k := by nlinarith
    _ = t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by field_simp
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by gcongr

theorem main_theorem_multivariate_polynomial_homogeneous : main_hypothesis_chain_multivariate_polynomial_homogeneous := by
  intro intro_hypothesis_5 h_intro_hypothesis intro_3 intro_hypothesis_2 h_intro_var_16 A d n W 𝔖 h𝔖 hcard
  have hL : growth_conditions n W.witness_degree W.nat_degree W.degree_bound_formula_smooth_frame_approximation_height_bounds W.scale W.witness_log_scale :=
    W.cubic_growth_dominance
  have ht : (20 : ℝ) ≤ W.witness_log_scale := by linarith [hL.growth_bound.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have height_eq_one_when_in_ring : 1 ≤ W.witness_log_scale := by linarith
  have htJ : ∀ i ≤ 500, W.witness_log_scale ^ i ≤ W.scale := fun i hi =>
    (pow_le_pow_right₀ height_eq_one_when_in_ring (by have := hL.b_lower_bound; omega)).trans hL.h_growth_bound_4
  have left_kernel_of_one_minus_eps : (361 : ℝ) ^ 2 ≤ W.scale := by
    nlinarith [pow_le_pow_left₀ (by norm_num) ht 4, htJ 4 (by norm_num)]
  have j_squared_eq_neg_one : 0 < W.scale := by linarith
  choose! y B hy using fun z (hz : z ∈ 𝔖) (j : Fin n) => h_intro_hypothesis W j z (h𝔖 z hz).1 (h𝔖 z hz).2
  set option_condition := 𝔖.biUnion fun z => Finset.univ.biUnion fun j => B z j
  have h_card_le_scale : (option_condition.card : ℝ) ≤ (prime_count_in_range W.scale : ℝ) / 50 + W.scale ^ 5 := by
    set X := 2 * W.witness_log_scale⁻¹ ^ 3 * prime_count_in_range W.scale + 2 * W.scale ^ 4
    have h1 : (option_condition.card : ℝ) ≤ 𝔖.card * n * X := by
      calc (option_condition.card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ j, ((B z j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
        _ ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X :=
            Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hy z hz j).2.2.2.1
        _ = 𝔖.card * n * X := by simp [mul_assoc]
    have hm : (n : ℝ) * 𝔖.card * W.witness_log_scale⁻¹ ^ 3 ≤ 1 / 100 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have cardinality_bound_3 : (n : ℝ) * 𝔖.card ≤ W.scale / 100 := by linarith [htJ 3 (by norm_num)]
    have hP : (0 : ℝ) ≤ prime_count_in_range W.scale := Nat.cast_nonneg _
    calc (option_condition.card : ℝ) ≤ 𝔖.card * n * X := h1
      _ = 2 * ((n * 𝔖.card * W.witness_log_scale⁻¹ ^ 3) * prime_count_in_range W.scale) +
          2 * ((n * 𝔖.card) * W.scale ^ 4) := by ring
      _ ≤ 2 * (1 / 100 * prime_count_in_range W.scale) + 2 * (W.scale / 100 * W.scale ^ 4) := by gcongr
      _ ≤ (prime_count_in_range W.scale : ℝ) / 50 + W.scale ^ 5 := by nlinarith [pow_pos j_squared_eq_neg_one 5]
  obtain ⟨h_card_roots_eq_deg, h_ball_bound⟩ := intro_hypothesis_5 W.scale left_kernel_of_one_minus_eps option_condition h_card_le_scale
  have mem : ∀ P ∈ primes_in_interval_multivariate_polynomial_homogeneous W.scale \ option_condition, P ∈ primes_in_interval_multivariate_polynomial_homogeneous W.scale :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hK := h_intro_var_16 W
  have is_homogeneous_2 : W.witness_log_scale ^ W.witness_degree ≤ (nat_ceil_pow W.witness_degree W.scale : ℝ) := Nat.le_ceil _
  refine ⟨{
    degree_bound_formula_smooth_frame_approximation_height_bounds := W.degree_bound_formula_smooth_frame_approximation_height_bounds
    height_basic_properties_hold := W.height_basic_properties_hold
    prime_count_in_range := primes_in_interval_multivariate_polynomial_homogeneous W.scale \ option_condition
    s_bound := ⌈W.scale ^ 10⌉₊
    homog_poly_degree := 11 * W.witness_log_scale
    prime_factor_log_bound := fun P hP => ⟨(h_ball_bound P (mem P hP)).2.2.1, (h_ball_bound P (mem P hP)).2.2.2⟩
    lam := nat_ceil_pow W.witness_degree W.scale
    κ := sum_lo_sq_times W.scale W.witness_sieve_set_construction
    κ₁ := sum_lo_times W.scale W.witness_sieve_set_construction
    κ' := module_map_teichmuller.energy_sum (inv_sq W.scale) W.witness_sieve_set_construction
    kappa_nonneg := le_trans (by positivity) hK.1
    expr_c_sqrt_scale_product := W.expr_c_sqrt_scale_product
    construct_jacket_instance := W.construct_jacket_instance
    greedy_basis_prop := W.greedy_basis_prop
    minkowski_axiom := fun P hP => (intro_hypothesis_2 W P (mem P hP)).1
    prime_factor_prop := fun P hP => (intro_hypothesis_2 W P (mem P hP)).2.2.2
    isExact := fun P hP => (intro_hypothesis_2 W P (mem P hP)).2.1
    prime_factor_property := fun P hP => (intro_hypothesis_2 W P (mem P hP)).2.2.1
    expr_d_parameterized_by_k_and_s := W.expr_d_parameterized_by_k_and_s
    root_height_bound_exists_root_height_bound_homogenization_3 := fun P hP => (intro_3 W).1 P (mem P hP)
    sizes := 𝔖
    sizes_nonneg := fun z hz => (sq_nonneg _).trans (h𝔖 z hz).1
    witness_exponent_floor := W.witness_exponent_floor
    witness_reciprocal_log := W.witness_reciprocal_log
    expr_a_scale_weighted_power_sum := W.expr_a_scale_weighted_power_sum
    expr_b_scale_weighted_power_sum := W.expr_b_scale_weighted_power_sum
    s_bound_2 := W.scale⁻¹ ^ 4
    lift := y
    lift_spec := fun z hz j => by
      obtain ⟨h1, h2, h3, -, h5⟩ := hy z hz j
      refine ⟨h1, h2, h3, fun P hP => h5 P (mem P hP) fun theta_in_nonunits => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, theta_in_nonunits⟩⟩
    sum_abs_finset := ⌊W.scale ^ (1 / 4 : ℝ)⌋₊
    eval_with_offset := W.scale ^ 3
    η := W.scale⁻¹ ^ 2
    sum_abs_ge_one := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    h_eta_pos_3 := by positivity }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { j_pow_div_le_card := h_card_roots_eq_deg
      prime_factor_bound := fun P hP => ⟨(h_ball_bound P (mem P hP)).1, (h_ball_bound P (mem P hP)).2.1⟩
      s_bound := Nat.le_ceil _
      homog_poly_degree := rfl
      degree_bound_formula_smooth_frame_approximation_height_bounds := hL.growth_bound.2.2
      lam := NNReal.coe_natCast _
      sqrt_three_tau_power_plus_tau_h := by dsimp only; exact_mod_cast hK
      expr_c_sqrt_scale_product := ?_
      expr_d_parameterized_by_k_and_s := fun k s hk hs0 hs => by dsimp only; exact_mod_cast (intro_3 W).2 k s hk hs0 hs
      witness_exponent_floor := Nat.floor_le (by positivity)
      witness_reciprocal_log := rfl
      expr_a_scale_weighted_power_sum := ?_
      expr_b_scale_weighted_power_sum := ?_
      s_bound_2 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      sum_abs_finset := rfl
      eval_with_offset := rfl
      η := rfl }
  · simp only [witness_data_multivariate_polynomial_homogeneous.expr_c_sqrt_scale_product, inv_sq, NNReal.coe_natCast, witness_data_multivariate_polynomial_homogeneous.witness_log_scale]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · simp only [witness_data_multivariate_polynomial_homogeneous.expr_a_scale_weighted_power_sum, NNReal.coe_natCast]
    have h0 := W.height_basic_properties_hold.nonneg
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.witness_log_scale ^ 19 ≤ W.witness_log_scale ^ W.witness_degree := by
      calc 4 * W.witness_log_scale ^ 19 ≤ W.witness_log_scale * W.witness_log_scale ^ 19 := by gcongr; linarith
        _ = W.witness_log_scale ^ 20 := by ring
        _ ≤ W.witness_log_scale ^ W.witness_degree := pow_le_pow_right₀ height_eq_one_when_in_ring hL.b_lower_bound
    have z_sub_x_ne_zero : 8 * W.witness_log_scale ^ 31 ≤ W.scale := by
      calc 8 * W.witness_log_scale ^ 31 ≤ W.witness_log_scale * W.witness_log_scale ^ 31 := by gcongr; linarith
        _ = W.witness_log_scale ^ 32 := by ring
        _ ≤ W.scale := htJ 32 (by norm_num)
    convert polynomial_inequality_t_X_Y_J_L height_eq_one_when_in_ring hX (by positivity) hL.growth_bound_2 z_sub_x_ne_zero hL.growth_bound.2.2 is_homogeneous_2
      using 2
    ring
  · simp only [witness_data_multivariate_polynomial_homogeneous.expr_b_scale_weighted_power_sum, NNReal.coe_natCast]
    have hb := hL.b_lower_bound
    refine exponential_inequality_t_k_L ht (by omega) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]

theorem witness_existence_proved : witness_existence_from_size_bound :=
  main_theorem_multivariate_polynomial_homogeneous (implies_count_bound_to_interval_multivariate_polynomial_homogeneous_3 prime_count_lower_bound_proof)
    (main_approximation_implication_instance_multivariate_polynomial_homogeneous diophantine_approximation_proved) (hypothesis_implies_conclusion_multivariate_polynomial_homogeneous main_hypothesis_holds_multivariate_polynomial_homogeneous_2)
    pseudorandom_generator_properties_holds main_scale_bound_theorem

end multivariate_polynomial_homogeneous
