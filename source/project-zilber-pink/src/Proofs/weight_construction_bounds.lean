import Proofs.minkowski_approximation

open scoped NNReal
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E
open bounded_height_framework.E.diophantine_sieve_construction (inv_sq nat_ceil_pow)

private theorem weight_t_lower_bound_20 {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.h_growth_conditions_2.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem weight_t_pow_le_J {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.h_growth_conditions_2.b_lower_bound
  exact (pow_le_pow_right₀ (by linarith [weight_t_lower_bound_20 W]) (by omega)).trans W.h_growth_conditions_2.growth_bound_ineq

private theorem prime_set_cardinality_bound_algebraic_number_theory_minkowski {n : ℕ} {t J : ℝ} (ht : 0 < t) (left_kernel_of_one_minus_eps : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * growth_sequence_moments.prime_count_in_range J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (growth_sequence_moments.prime_count_in_range J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * growth_sequence_moments.prime_count_in_range J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have h_sum_bound_31 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h_smooth_scale_invariant : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [h_smooth_scale_invariant]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (growth_sequence_moments.prime_count_in_range J))
  have conjecture_main_3 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_pow_ineq_4 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) h_sum_bound_31
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * growth_sequence_moments.prime_count_in_range J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (growth_sequence_moments.prime_count_in_range J : ℝ) / 50 + J ^ 5 := by linarith

private theorem weight_error_term_bound {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve d n) :
    0 ≤ W.def_sieve_inequality_chain_bounds_2 ∧ W.def_sieve_inequality_chain_bounds_2 ≤ ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.h_growth_conditions_2
  have hb := hB.b_lower_bound
  have t_lower_bound_4 := weight_t_lower_bound_20 W
  have height_of_finite_family_nonneg : 0 ≤ W.t := by linarith
  have main_hypothesis_bundle_instance : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have h_a_le_l : W.def_sieve_inequality_chain_bounds_2 = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.def_sieve_inequality_chain_bounds_2
    ring
  rw [h_a_le_l]
  refine ⟨by positivity, ?_⟩
  have h_t_pow_bound_2 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg height_of_finite_family_nonneg 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ main_hypothesis_bundle_instance (by omega)
  have h_eight_t_cubed_le_j : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg height_of_finite_family_nonneg 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := weight_t_pow_le_J W (by norm_num)
  exact diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.polynomial_inequality_bound_sieve_inequality_chain_bounds_2 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ main_hypothesis_bundle_instance h_t_pow_bound_2
    (pow_nonneg height_of_finite_family_nonneg _) hB.t_pow_c_le_j h_eight_t_cubed_le_j hc₀ hB.t_lower_bound.2.2 diophantine_sieve_construction.le_nat_ceil_pow

theorem weight_construction_existence (intro_hypothesis_9 : prime_set_approximation_property) (h_one_le_pow_10 : diophantine_sieve_construction.main_approximation_existence_approximation_framework) (range_bdd_above : diophantine_sieve_construction.moment_and_weight_bounds)
    (one_point_weighted_sum_probabilistic_independence_bounds : diophantine_sieve_construction.character_sum_properties) (hK : diophantine_sieve_construction.witness_parameter_bounds_prop)
    {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : chain_threshold_structure d n, automorphic_data_axioms S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ prime_finset_from_J W.J ∧ S.κ' = module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ∧ S.lam = (nat_ceil_pow W.b W.t : ℝ≥0) := by
  have hB := W.h_growth_conditions_2
  have hb := hB.b_lower_bound
  have t_lower_bound_4 := weight_t_lower_bound_20 W
  have height_of_finite_family_nonneg : 0 ≤ W.t := by linarith
  have h_t_pos : 0 < W.t := by linarith
  have h_pos_2 : 0 < W.J := by linarith [hB.U36_one_plus_U_bound]
  have hJ1 : 1 ≤ W.J := by linarith [hB.U36_one_plus_U_bound]
  have h_sq_lower : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) t_lower_bound_4 4
    have := weight_t_pow_le_J W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have t_sq_le_j : W.t ^ 2 ≤ 2 * W.J := by linarith [weight_t_pow_le_J W (i := 2) (by norm_num)]
  have h_t_cubed_le_j : W.t ^ 3 ≤ W.J := weight_t_pow_le_J W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y W.floor_t_pow_b_plus_5 ∧
        d.D y ≤ (1 + W.three_div_sqrt_t) * ((j : ℕ) + 1) * diophantine_sieve_construction.entropy_bound_function W.t W.Λ * z + W.def_sieve_inequality_chain_bounds_2 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * growth_sequence_moments.prime_count_in_range W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ prime_finset_from_J W.J, P ∉ B → ∃ E,
          good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (fun _ : Unit => probabilistic_independence_bounds.shifted_index_map z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.field_map P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.def_sieve_inequality_chain_bounds_3 := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := h_one_le_pow_10 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_one_le_pow_10 W j (W.t ^ 2) le_rfl t_sq_le_j
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B h_choose_5 using hlift
  set option_condition : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have ht_result : (option_condition.card : ℝ) ≤ (growth_sequence_moments.prime_count_in_range W.J : ℝ) / 50 + W.J ^ 5 :=
    prime_set_cardinality_bound_algebraic_number_theory_minkowski h_t_pos h_pos_2 h_t_cubed_le_j hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := h_choose_5 z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, h_ball_bound_2⟩ := intro_hypothesis_9 W.J h_sq_lower option_condition ht_result
  have hsub : prime_finset_from_J W.J \ option_condition ⊆ prime_finset_from_J W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := prime_finset_from_J W.J \ option_condition
    pmin := ⌈W.J ^ 10⌉₊
    linear_poly_t := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, nonvanishing_log_representation⟩ := h_ball_bound_2 P (hsub hP)
      exact ⟨hceil, nonvanishing_log_representation.trans (by linarith [hB.log_bound_by_c])⟩
    lam := (nat_ceil_pow W.b W.t : ℝ≥0)
    κ := diophantine_sieve_construction.entropy_bound_function W.t W.Λ
    κ₁ := diophantine_sieve_construction.sum_lo_times W.t W.Λ
    κ' := module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ
    kappa_nonneg := le_trans (by positivity) hKW.1
    teichmuller_lift_zero_teichmuller_lift_aggregation := W.def_sieve_inequality_chain_bounds_4
    ζ := W.ζ
    ζ' := W.ζ'
    property_row_ops_weighted_comb := fun P hP => (one_point_weighted_sum_probabilistic_independence_bounds W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := one_point_weighted_sum_probabilistic_independence_bounds W P (hsub hP)
      exact hunit
    exact := fun P hP => (one_point_weighted_sum_probabilistic_independence_bounds W P (hsub hP)).2.1
    Z_satisfies_relation := fun P hP => by
      obtain ⟨-, -, box_extension_bound, -⟩ := one_point_weighted_sum_probabilistic_independence_bounds W P (hsub hP)
      exact box_extension_bound
    threshold_function := W.weighted_sum_bound_smooth_number_sieve_bounds
    tuple_x := fun P hP => (range_bdd_above W).1 P (hsub hP)
    sizes := 𝔖
    sizes_nonneg := fun z hz => le_trans (pow_nonneg height_of_finite_family_nonneg 2) (h𝔖 z hz).1
    threshold_natural := W.floor_t_pow_b_plus_5
    hL := W.three_div_sqrt_t
    false_paired_element_from_galois := W.def_sieve_inequality_chain_bounds_2
    eL := W.def_sieve_inequality_chain_bounds_3
    threshold_value := W.J⁻¹ ^ 4
    lift := y
    h_chain_threshold := by
      intro z hz j
      obtain ⟨hfin, almost_every, total_coeff_degree, -, box_extension_bound⟩ := h_choose_5 z j (h𝔖 z hz)
      refine ⟨hfin, almost_every, total_coeff_degree,
        fun P hP => box_extension_bound P (hsub hP) fun theta_in_nonunits => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, theta_in_nonunits⟩⟩
    cubic_rational_function_identity := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    data_structure_height_bounds_and_theta_series_approximation := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    h_eta_pos_3 := pow_pos (inv_pos.2 h_pos_2) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      holds_for_small_eta := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := h_ball_bound_2 P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      linear_poly_t := rfl
      c₀ := hB.t_lower_bound.2.2
      lam := NNReal.coe_natCast _
      entropy_bound_function := ?_
      teichmuller_lift_zero_teichmuller_lift_aggregation := ?_
      threshold_function := ?_
      threshold_natural := Nat.floor_le (pow_nonneg height_of_finite_family_nonneg _)
      hL := rfl
      false_paired_element_from_galois := ?_
      eL := ?_
      threshold_value := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      cubic_rational_function_identity := rfl
      data_structure_height_bounds_and_theta_series_approximation := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.def_sieve_inequality_chain_bounds_4 inv_sq
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (range_bdd_above W).2
  · exact weight_error_term_bound W
  · unfold diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.def_sieve_inequality_chain_bounds_3
    have w_lower_bound : 5 ≤ W.b := by omega
    refine diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.polynomial_inequality_bound_sieve_inequality_chain_bounds_3 W.t _ (W.b - 5) t_lower_bound_4 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel w_lower_bound]
    exact diophantine_sieve_construction.le_nat_ceil_pow

end bounded_height_framework.algebraic_number_theory_minkowski
