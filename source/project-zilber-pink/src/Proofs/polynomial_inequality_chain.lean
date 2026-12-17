import Proofs.diophantine_sieve_data

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

theorem polynomial_inequality_bound_sieve_inequality_chain_bounds_2 (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (log_height_nonneg_2 : 0 ≤ Y) (hY : Y ≤ J)
    (left_kernel_of_one_minus_eps : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have top_level_sigma_equals_base : 0 < t := by linarith
  have t_pow_pos : 0 < t ^ 17 := pow_pos top_level_sigma_equals_base 17
  have schwarz_form_and_metric_smoothness : 0 ≤ X := le_trans (by positivity) hX
  have eisenstein_lambert_series : 0 ≤ J := le_trans (by positivity) left_kernel_of_one_minus_eps
  rw [le_div_iff₀ t_pow_pos]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY log_height_nonneg_2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 schwarz_form_and_metric_smoothness]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg schwarz_form_and_metric_smoothness schwarz_form_and_metric_smoothness)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL schwarz_form_and_metric_smoothness (schwarz_form_and_metric_smoothness.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 eisenstein_lambert_series

theorem polynomial_inequality_bound_sieve_inequality_chain_bounds_3 (t L : ℝ) (k : ℕ) (t_ge_twenty : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have top_level_sigma_equals_base : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have real_commutation_property : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have g_inverse_lipschitz : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right t_ge_twenty (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

theorem main_conditional_chain_holds : main_conditional_chain := by
  intro intro_hypothesis_9 h_one_le_pow_10 range_bdd_above one_point_weighted_sum_probabilistic_independence_bounds hK A d n W 𝔖 h𝔖 hc
  have hB := W.h_growth_conditions_2
  have t_ge_twenty : (20 : ℝ) ≤ W.t := by
    have h := hB.t_lower_bound.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ W.t
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.growth_bound_ineq
  have transpose_J_fromRows_identity : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.b_lower_bound; omega)).trans tb
  have wj_pos : 0 < W.J := by have := hB.U36_one_plus_U_bound; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.U36_one_plus_U_bound; linarith
  have sq_lower_bound_2 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) t_ge_twenty 4
    have := transpose_J_fromRows_identity 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have h_t_sq_bound : W.t ^ 2 ≤ 2 * W.J := by have := transpose_J_fromRows_identity 2 (by norm_num); linarith
  have h_t3_le_j : W.t ^ 3 ≤ W.J := transpose_J_fromRows_identity 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y W.floor_t_pow_b_plus_5 ∧ d.D y ≤ (1 + W.three_div_sqrt_t) * ((j : ℕ) + 1) * entropy_bound_function W.t W.Λ * z + W.def_sieve_inequality_chain_bounds_2 ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * prime_count_in_range W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ prime_finset_from_J W.J, P ∉ B → ∃ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (fun _ : Unit => probabilistic_independence_bounds.shifted_index_map z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.field_map P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.def_sieve_inequality_chain_bounds_3) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := h_one_le_pow_10 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_one_le_pow_10 W j (W.t ^ 2) le_rfl h_t_sq_bound
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B h_choose_5 using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with h_ball_def
  have h_ball_card_bound : (Ball.card : ℝ) ≤ (prime_count_in_range W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * prime_count_in_range W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (h_choose_5 z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have max_coefficient_norm : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have inv_pow_nonneg : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) inv_pow_nonneg
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [max_coefficient_norm]
    have cardinality_bound_4 : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right cardinality_bound_4 (by positivity)
    have hP0 : (0 : ℝ) ≤ prime_count_in_range W.J := Nat.cast_nonneg _
    have g_inverse_lipschitz := mul_le_mul_of_nonneg_right e1 hP0
    have j_extended_combined_conditions : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * prime_count_in_range W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (prime_count_in_range W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, h_ball_bound_2⟩ := intro_hypothesis_9 W.J sq_lower_bound_2 Ball h_ball_card_bound
  have hsub : ∀ P ∈ prime_finset_from_J W.J \ Ball, P ∈ prime_finset_from_J W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((nat_ceil_pow W.b W.t : ℝ≥0) : ℝ) = ((nat_ceil_pow W.b W.t : ℕ) : ℝ) := NNReal.coe_natCast _
  have is_homogeneous_2 : W.t ^ W.b ≤ ((nat_ceil_pow W.b W.t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := prime_finset_from_J W.J \ Ball
    pmin := ⌈W.J ^ 10⌉₊
    linear_poly_t := 11 * W.t
    hP := fun P hP => ⟨(h_ball_bound_2 P (hsub P hP)).2.2.1, (h_ball_bound_2 P (hsub P hP)).2.2.2.trans (by linarith [hB.log_bound_by_c])⟩
    lam := (nat_ceil_pow W.b W.t : ℝ≥0)
    κ := entropy_bound_function W.t W.Λ
    κ₁ := sum_lo_times W.t W.Λ
    κ' := module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ
    kappa_nonneg := le_trans (by positivity) hKW.1
    teichmuller_lift_zero_teichmuller_lift_aggregation := W.def_sieve_inequality_chain_bounds_4
    ζ := W.ζ
    ζ' := W.ζ'
    property_row_ops_weighted_comb := fun P hP => (one_point_weighted_sum_probabilistic_independence_bounds W P (hsub P hP)).1
    unit := by
      intro P hP
      exact (one_point_weighted_sum_probabilistic_independence_bounds W P (hsub P hP)).2.2.2
    exact := fun P hP => (one_point_weighted_sum_probabilistic_independence_bounds W P (hsub P hP)).2.1
    Z_satisfies_relation := by
      intro P hP
      exact (one_point_weighted_sum_probabilistic_independence_bounds W P (hsub P hP)).2.2.1
    threshold_function := W.weighted_sum_bound_smooth_number_sieve_bounds
    tuple_x := by
      intro P hP
      exact (range_bdd_above W).1 P (hsub P hP)
    sizes := 𝔖
    sizes_nonneg := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    threshold_natural := W.floor_t_pow_b_plus_5
    hL := W.three_div_sqrt_t
    false_paired_element_from_galois := W.def_sieve_inequality_chain_bounds_2
    eL := W.def_sieve_inequality_chain_bounds_3
    threshold_value := W.J⁻¹ ^ 4
    lift := y
    h_chain_threshold := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := h_choose_5 z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun theta_in_nonunits => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, theta_in_nonunits⟩⟩
    cubic_rational_function_identity := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    data_structure_height_bounds_and_theta_series_approximation := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    h_eta_pos_3 := pow_pos (inv_pos.2 wj_pos) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { card := hcard
      holds_for_small_eta := fun P hP => ⟨(h_ball_bound_2 P (hsub P hP)).1, (h_ball_bound_2 P (hsub P hP)).2.1⟩
      pmin := Nat.le_ceil _
      linear_poly_t := rfl
      c₀ := hB.t_lower_bound.2.2
      lam := ?_
      entropy_bound_function := ?_
      teichmuller_lift_zero_teichmuller_lift_aggregation := ?_
      threshold_function := ?_
      threshold_natural := Nat.floor_le (pow_nonneg t0 _)
      hL := rfl
      false_paired_element_from_galois := ?_
      eL := ?_
      threshold_value := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      cubic_rational_function_identity := rfl
      data_structure_height_bounds_and_theta_series_approximation := rfl
      η := rfl }
  · show ((nat_ceil_pow W.b W.t : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
  · show ((nat_ceil_pow W.b W.t : ℝ≥0) : ℝ) ^ 2 / 3 ≤ entropy_bound_function W.t W.Λ ∧ entropy_bound_function W.t W.Λ ≤ module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ∧
      module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * entropy_bound_function W.t W.Λ ∧
      module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ≤ 2 / 5 * ((nat_ceil_pow W.b W.t : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.def_sieve_inequality_chain_bounds_4 ∧ W.def_sieve_inequality_chain_bounds_4 ≤ √(2 * n) * ((nat_ceil_pow W.b W.t : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold main_construction_data_additive_combinatorics_sieve.def_sieve_inequality_chain_bounds_4 inv_sq
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * W.t⁻¹ ^ 2 * ((nat_ceil_pow W.b W.t : ℕ) : ℝ) =
      √(2 * n) * ((nat_ceil_pow W.b W.t : ℕ) : ℝ) / W.t ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.weighted_sum_bound_smooth_number_sieve_bounds k s ∧ W.weighted_sum_bound_smooth_number_sieve_bounds k s ≤ n * ((nat_ceil_pow W.b W.t : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (range_bdd_above W).2 k s hk hs0 hs
  · show 0 ≤ W.def_sieve_inequality_chain_bounds_2 ∧ W.def_sieve_inequality_chain_bounds_2 ≤ ((nat_ceil_pow W.b W.t : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.def_sieve_inequality_chain_bounds_2 = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold main_construction_data_additive_combinatorics_sieve.def_sieve_inequality_chain_bounds_2
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have h_pow_le_pow_30 : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.b_lower_bound; omega)
      have u_pow_pos := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right t_ge_twenty u_pow_pos
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := h_pow_le_pow_30
    have cubic_bound : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := transpose_J_fromRows_identity 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right t_ge_twenty h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact polynomial_inequality_bound_sieve_inequality_chain_bounds_2 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.t_pow_c_le_j cubic_bound c0 hB.t_lower_bound.2.2 is_homogeneous_2
  · show W.def_sieve_inequality_chain_bounds_3 ≤ ((nat_ceil_pow W.b W.t : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold main_construction_data_additive_combinatorics_sieve.def_sieve_inequality_chain_bounds_3
    have w_lower_bound : 5 ≤ W.b := by have := hB.b_lower_bound; omega
    refine polynomial_inequality_bound_sieve_inequality_chain_bounds_3 W.t _ (W.b - 5) t_ge_twenty (by have := hB.b_lower_bound; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel w_lower_bound]
    exact is_homogeneous_2

end bounded_height_framework.E.diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve
