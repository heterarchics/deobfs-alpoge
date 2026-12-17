import Proofs.sieve_bilinear_implication_chain
import Proofs.prime_power_smooth_sieve

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant

private theorem pow_one_twentieth_mul {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast left_kernel_of_one_minus_eps]
  congr 1
  ring

private theorem exp_dominates_power_of_two {u : ℕ} (hu : 5 ≤ u) :
    ((2 ^ (u + 2) : ℕ) : ℝ) ≤ Real.exp u := by
  have hl := Real.log_two_lt_d9
  have h_last_bound_2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have hle : ((u + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
    push_cast
    nlinarith
  calc ((2 ^ (u + 2) : ℕ) : ℝ) = Real.exp (Real.log 2) ^ (u + 2) := by
        rw [Real.exp_log (by norm_num)]; push_cast; ring
    _ = Real.exp (((u + 2 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp u := Real.exp_le_exp.2 hle

private theorem bin_entropy_bound {u N x t q : ℝ} (hu : 100 ≤ u) (hN : 1 ≤ N)
    (h_nu_in_lattice : N ≤ Real.exp u) (hx : 1 ≤ x) (hxu : x ≤ u) (hut : u ^ 20 ≤ t) (h2u : 2 * u ≤ t)
    (hxt : 2 + 11 * x * t ≤ t ^ 2)
    (zero_character_bounded_denominator : 0 ≤ q) (hq : q ≤ 300 * Real.exp (-10 * t)) :
    √(Real.binEntropy q + q * (x * (11 * t))) ≤ 1 / (40 * u ^ 6 * N * x) := by
  have height_of_finite_family_nonneg : 0 ≤ t := le_trans (by positivity) hut
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-10 * t) ≤ 1 / 1000 := by
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    have h1 := Real.add_one_le_exp (10 * t)
    have hu2 : (100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    have : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact inv_anti₀ (by norm_num) (by linarith)
  have integral_valued_implies_bounded_denominator : q ≤ 1 := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hss := Real.mul_self_sqrt zero_character_bounded_denominator
  have hs1 : √q ≤ 1 := Real.sqrt_le_one.mpr integral_valued_implies_bounded_denominator
  have hqs : q ≤ √q :=
    calc q = √q * √q := hss.symm
      _ ≤ √q * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = √q := mul_one _
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hsq : √q ≤ 18 * Real.exp (-5 * t) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; linarith [Real.exp_pos (-10 * t)]⟩
  have hY : Real.binEntropy q + q * (x * (11 * t)) ≤ 18 * t ^ 2 * Real.exp (-5 * t) :=
    calc Real.binEntropy q + q * (x * (11 * t)) ≤ 2 * √q + √q * (x * (11 * t)) :=
          add_le_add (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.bin_entropy_le_sqrt_modular_update_probability zero_character_bounded_denominator integral_valued_implies_bounded_denominator)
            (mul_le_mul_of_nonneg_right hqs (by positivity))
      _ = √q * (2 + 11 * x * t) := by ring
      _ ≤ (18 * Real.exp (-5 * t)) * t ^ 2 := mul_le_mul hsq hxt (by positivity) (by positivity)
      _ = 18 * t ^ 2 * Real.exp (-5 * t) := by ring
  have hc : 40 * u ^ 6 * N * x ≤ 40 * u ^ 7 * Real.exp u :=
    calc 40 * u ^ 6 * N * x ≤ 40 * u ^ 6 * Real.exp u * u := by gcongr
      _ = 40 * u ^ 7 * Real.exp u := by ring
  have hu3 : (28800 : ℝ) ≤ u ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hu 3
    norm_num at this
    linarith
  have h_exp_bound_5 : Real.exp u ^ 2 ≤ Real.exp t := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hT : 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ Real.exp (5 * t) :=
    calc 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ 18 * t ^ 2 * (40 * u ^ 7 * Real.exp u) ^ 2 := by
          gcongr
      _ = (28800 * u ^ 14) * t ^ 2 * Real.exp u ^ 2 := by ring
      _ ≤ (u ^ 3 * u ^ 14) * t ^ 2 * Real.exp t := by gcongr
      _ = u ^ 17 * t ^ 2 * Real.exp t := by ring
      _ ≤ t * t ^ 2 * Real.exp t := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hut
      _ = t ^ 3 * Real.exp t := by ring
      _ ≤ Real.exp t ^ 3 * Real.exp t := by gcongr
      _ ≤ Real.exp (5 * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hcpos : 0 < 40 * u ^ 6 * N * x := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, hY.trans ?_⟩
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  calc 18 * t ^ 2 * Real.exp (-5 * t) * (40 * u ^ 6 * N * x) ^ 2
      = 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 * Real.exp (-5 * t) := by ring
    _ ≤ Real.exp (5 * t) * Real.exp (-5 * t) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num

private theorem existence_large_primes_finset {d J t : ℝ} {U : ℕ} (hd : d ≤ Real.exp t) (hJ1 : 1 ≤ J)
    (left_kernel_of_one_minus_eps : J ≤ Real.exp t) (hU : (2 * U ^ 13 : ℝ) < Real.exp t) (ht : 100 ≤ t) :
    ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      d * J ^ 6 < 𝒬.card := by
  set e := Real.exp t with he
  have he1 : 1 ≤ e := Real.one_le_exp (by linarith)
  have he0 : 0 ≤ e := by linarith
  have hte : 1 + t ≤ e := by linarith [Real.add_one_le_exp t]
  have e_ge_361_sq : (361 : ℝ) ^ 2 ≤ e := by
    have : (361 : ℝ) ^ 2 ≤ t ^ 6 / 720 := by
      have := pow_le_pow_left₀ (by norm_num) ht 6
      linarith
    have reduction_coordinate_height_dichotomy := Real.pow_div_factorial_le_exp (x := t) (by linarith) 6
    norm_num [Nat.factorial] at reduction_coordinate_height_dichotomy
    linarith
  refine ⟨bounded_height_framework_2.E.prime_finset_from_J e, fun q hq => ?_, ?_⟩
  · obtain ⟨-, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := bounded_height_framework_2.E.sieve_data_bundle.prime_power_bound_smooth_number_sieve_bounds he0 hq
    have h_e_le_e_pow_10 : e ≤ e ^ 10 := le_self_pow₀ he1 (by norm_num)
    refine ⟨by exact_mod_cast hU.trans_le (h_e_le_e_pow_10.trans integral_valued_implies_bounded_denominator), ?_⟩
    have zero_character_bounded_denominator : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    rw [Real.log_le_iff_le_exp zero_character_bounded_denominator]
    calc ((q : ℕ) : ℝ) ≤ 2 * e ^ 10 := norm_inv_two_rat_le_one
      _ ≤ Real.exp 1 * Real.exp (10 * t) := by
          gcongr
          · linarith [Real.add_one_le_exp 1]
          · rw [he, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp (1 + 10 * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  · rw [bounded_height_framework_2.E.sieve_data_bundle.card_eq_finite_sum]
    have hc := bounded_height_framework_2.E.sieve_data_bundle.approximation_transfer_3.power_inequality_prop_power_inequality_approximation e e_ge_361_sq
    have one_lt_e : 1 < e := by linarith
    calc d * J ^ 6 ≤ e * e ^ 6 := by
          gcongr
      _ = e ^ 7 := by ring
      _ < e ^ 9 := pow_lt_pow_right₀ one_lt_e (by norm_num)
      _ ≤ _ := hc

theorem condition_i_implication : condition_i := by
  intro hB A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨is_homogeneous_5, hb_result_2, -, ⟨dioph_component, -, -⟩, -, h_cardinality_bound_2, h_sieve_inequality, pred_trace, hcard, h_extra_bound_4, destructured_hypothesis, hnt⟩ := hB hP
  obtain ⟨⟨hQ, hn, n_lt_q, h_vol_lower_bound, hUt⟩, -, -, ⟨h_bit_decode_eq, total_coeff_degree⟩, ⟨-, -, -, log_height_upper_bound_height_bounds_and_monotonicity⟩, -⟩ := hP.par
  have h_log_norm_eq_2 := hP.sigma_tendsto_at_top.log2_le_level
  obtain ⟨aeval_tower_composition_algebra_tower_analytic_eval, h_sum_elim_2, sum_elim_poly_definable, h_eq_component, matrix_property, -, h_idempotent_6, eη⟩ := hP.above.eq
  have hN := hP.num
  have h_j_ge_twenty : (20 : ℝ) ≤ J := hP.sigma_tendsto_at_top.U36_one_plus_U_bound
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  set w : ℝ := J ^ (1 / 20 : ℝ)
  have house_pow_le_pow_house := pow_one_twentieth_mul j_squared_eq_neg_one
  have frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : w ^ 20 = J := by rw [house_pow_le_pow_house]; norm_num
  have e2 : J ^ (1 / 10 : ℝ) = w ^ 2 := by rw [house_pow_le_pow_house]; norm_num
  have bounded_rational_projection_from_linear_map : J ^ (1 / 5 : ℝ) = w ^ 4 := by rw [house_pow_le_pow_house]; norm_num
  have bounded_height_and_index_main_implication : J ^ (1 / 4 : ℝ) = w ^ 5 := by rw [house_pow_le_pow_house]; norm_num
  have house_pow_eq : J ^ (11 / 2 : ℝ) = w ^ 110 := by rw [house_pow_le_pow_house]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hVU : V ≤ U := (Nat.le_mul_of_pos_left V (by positivity)).trans dioph_component
  have lower_bound_u : 100 ≤ U :=
    calc 100 ≤ Q := hQ
      _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := dioph_component
  have hu : (100 : ℝ) ≤ U := by exact_mod_cast lower_bound_u
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hu0 : (0 : ℝ) < U := by linarith
  have ratio_le_sum_cross : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_one_le_pow_11 : (8 : ℝ) ≤ V := by exact_mod_cast h_vol_lower_bound
  have ten_n_le_u : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) n_lt_q
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := dioph_component
  have norm_sq_eq_4 : (n : ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pow_le_t : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have hut : (U : ℝ) ≤ t := by simpa using pow_le_t 1 (by norm_num)
  have flat_subproperty_from_valuation_separation : 1 ≤ t := hu1.trans hut
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have l_ne_one : (1 : ℝ) ≤ S.lam := (one_le_pow₀ flat_subproperty_from_valuation_separation).trans is_homogeneous_5
  rw [e2] at hb_result_2
  rw [bounded_rational_projection_from_linear_map] at h_extra_bound_4
  rw [bounded_height_and_index_main_implication] at destructured_hypothesis
  have h_const_apply : t ≤ w := by
    have h_sq_le_2 : t ^ 2 ≤ w ^ 2 :=
      calc t ^ 2 ≤ t ^ 20 * t ^ 29 := by
            rw [← pow_add]; exact pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by norm_num)
        _ ≤ S.lam * t ^ 29 := by gcongr
        _ ≤ w ^ 2 := hb_result_2
    nlinarith only [h_sq_le_2, height_of_finite_family_nonneg, hw1]
  have h_log_height_9 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ flat_subproperty_from_valuation_separation)).trans hb_result_2
  have huw : ∀ k ≤ 60, (U : ℝ) ^ k ≤ w := fun k hk => (pow_le_t k hk).trans h_const_apply
  have hmul : ∀ (c : ℝ) (k : ℕ), c ≤ 100 → k < 60 → c * (U : ℝ) ^ k ≤ w := fun c k hc hk =>
    calc c * (U : ℝ) ^ k ≤ U * (U : ℝ) ^ k := by gcongr; linarith
      _ = (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := huw (k + 1) (by omega)
  have h_uv_bound_2 : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → c ≤ 100 → k < 59 → c * (U : ℝ) ^ k * V ≤ w :=
    fun c k hc0 hc hk =>
    calc c * (U : ℝ) ^ k * V ≤ c * (U : ℝ) ^ k * U := by gcongr
      _ = c * (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := hmul c (k + 1) hc (by omega)
  have j_le_vj : J ≤ V * J := le_mul_of_one_le_left j_squared_eq_neg_one (by linarith)
  have t_lower_bound_4 : (2000 : ℝ) ≤ t := by
    have := pow_le_pow_left₀ (by norm_num) hu 2
    linarith [pow_le_t 2 (by norm_num)]
  have h_poly_ineq_3 : (1000 : ℝ) ≤ Real.exp (10 * t) := by linarith [Real.add_one_le_exp (10 * t)]
  have h_mul_le_mul_18 := mul_le_mul_of_nonneg_right hnt height_of_finite_family_nonneg
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hNe : (((2 ^ (U + 2) : ℕ) : ℝ)) ≤ Real.exp U := exp_dominates_power_of_two (by omega)
  have hN1 : (1 : ℝ) ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨⟨lower_bound_u, hn, ten_n_le_u⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩,
    ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, flat_subproperty_from_valuation_separation, ?_⟩, ⟨?_, total_coeff_degree, ?_, ?_⟩, ?_⟩
  · change (U : ℝ) ^ 30 ≤ S.lam
    exact (pow_le_t 30 (by norm_num)).trans ((le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)).trans is_homogeneous_5)
  · change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ
    rw [matrix_property, h_eq_component]
    linarith [hN.sum_lo_sq_times.1, hN.sum_lo_sq_times.2.1]
  · change S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [matrix_property, h_eq_component]
    exact hN.sum_lo_sq_times.2.2.2
  · change U ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.quadratic_fourier_condition
    have hx : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) l_ne_one
    have hc : (⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℝ) ≤ 2 * ((U : ℝ) ^ 9 * S.lam) := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (U : ℝ) ^ 9 * S.lam)]
    have h_sq_le_pow4 : 2 * (U : ℝ) ^ 24 ≤ t ^ 29 :=
      calc 2 * (U : ℝ) ^ 24 ≤ U * (U : ℝ) ^ 24 := by gcongr; linarith
        _ = (U : ℝ) ^ 25 := by ring
        _ ≤ t := pow_le_t 25 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)
    have : (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.quadratic_fourier_condition :=
      calc (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ (U : ℝ) ^ 15 * (2 * ((U : ℝ) ^ 9 * S.lam)) := by
            gcongr
        _ = 2 * (U : ℝ) ^ 24 * S.lam := by ring
        _ ≤ t ^ 29 * S.lam := by gcongr
        _ ≤ w ^ 2 := by linarith
        _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
        _ ≤ S.quadratic_fourier_condition := h_extra_bound_4
    exact_mod_cast this
  · change (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.data_structure_height_bounds_and_theta_series_approximation
    rw [h_idempotent_6, hN.data_structure_height_bounds_and_theta_series_approximation, ← frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
    have apply_bound_lemma := h_uv_bound_2 1 17 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 17 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.sqrt_eight_lambda_eta ≤ 1
    exact pred_trace.trans ((div_le_one (by linarith)).2 flat_subproperty_from_valuation_separation)
  · change 2 * U ^ 13 < S.pmin
    rw [h_sum_elim_2]
    have hp := hN.pmin
    rw [← frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant] at hp
    have : (2 * U ^ 13 : ℝ) < S₀.pmin :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ w := huw 14 (by norm_num)
        _ ≤ (w ^ 20) ^ 10 := by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num)
        _ ≤ S₀.pmin := hp
    exact_mod_cast this
  · change (U : ℝ) ^ 60 * (S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 3) ≤ V * J
    rw [aeval_tower_composition_algebra_tower_analytic_eval]
    have h_div_le_self := pow_le_t 60 le_rfl
    refine le_trans ?_ j_le_vj
    calc (U : ℝ) ^ 60 * (2000 * (S.quadratic_fourier_condition : ℝ) ^ 3) = ((U : ℝ) ^ 60 * 2000) * (S.quadratic_fourier_condition : ℝ) ^ 3 := by ring
      _ ≤ (t * t) * (w ^ 5) ^ 3 := by gcongr
      _ ≤ (w * w) * (w ^ 5) ^ 3 := by gcongr
      _ = w ^ 17 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  · change (U : ℝ) ^ 15 * S.sieve_constant ≤ J ^ (11 / 2 : ℝ)
    rw [house_pow_eq]
    have hl' : S.sieve_constant ≤ 24 * (w ^ 20) ^ 5 := by rw [frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact h_sieve_inequality
    have h_sq_le_pow4 := hmul 24 15 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 15 * S.sieve_constant ≤ (U : ℝ) ^ 15 * (24 * (w ^ 20) ^ 5) := by gcongr
      _ = (24 * (U : ℝ) ^ 15) * w ^ 100 := by ring
      _ ≤ w * w ^ 100 := by gcongr
      _ = w ^ 101 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change 40 * S.quadratic_fourier_condition * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * J))) / S.η ≤ J ^ (11 / 2 : ℝ)
    rw [eη, hN.η, inv_pow, div_inv_eq_mul, house_pow_eq, ← frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
    have h_bound_88 := h_uv_bound_2 40 15 (by norm_num) (by norm_num) (by norm_num)
    calc 40 * S.quadratic_fourier_condition * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))) * (w ^ 20) ^ 2
        = (40 * (U : ℝ) ^ 15 * V) * S.quadratic_fourier_condition * (S.lam : ℝ) ^ 2 * w ^ 60 := by ring
      _ ≤ w * w ^ 5 * (w ^ 2) ^ 2 * w ^ 60 := by gcongr
      _ = w ^ 70 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 15 * (V * J) ^ 2 ≤ J ^ (11 / 2 : ℝ)
    rw [house_pow_eq, ← frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
    have h_pow_le_3 := h_uv_bound_2 1 15 (by norm_num) (by norm_num) (by norm_num)
    have hV2 : (V : ℝ) ^ 2 ≤ (U : ℝ) * V := by rw [sq]; gcongr
    calc (U : ℝ) ^ 15 * (V * w ^ 20) ^ 2 = (U : ℝ) ^ 15 * V ^ 2 * (w ^ 20) ^ 2 := by ring
      _ ≤ (U : ℝ) ^ 15 * (U * V) * (w ^ 20) ^ 2 := by gcongr
      _ = (1 * (U : ℝ) ^ 16 * V) * (w ^ 20) ^ 2 := by ring
      _ ≤ w * (w ^ 20) ^ 2 := by gcongr; exact h_uv_bound_2 1 16 (by norm_num) (by norm_num) (by norm_num)
      _ = w ^ 41 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 2 * J ^ (11 / 2 : ℝ) < S.card
    rw [house_pow_eq]
    have hc' : (w ^ 20) ^ 8 ≤ S.card := by rw [frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact hcard
    calc (U : ℝ) ^ 2 * w ^ 110 < (U : ℝ) ^ 3 * w ^ 110 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by norm_num)) (by positivity)
      _ ≤ w * w ^ 110 := by gcongr; exact huw 3 (by norm_num)
      _ = w ^ 111 := by ring
      _ ≤ w ^ 160 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 8 := by ring
      _ ≤ S.card := hc'
  · change Real.exp (-10 * t) ≤ 1 / 1000
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h_poly_ineq_3
  · change (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * S.linear_poly_t - t ^ 2) ≤
      Real.exp (-10 * t)
    rw [sum_elim_poly_definable, hN.linear_poly_t]
    have ineq_bound : n * (11 * t) - t ^ 2 ≤ -20 * t := by linarith
    have hA : (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ Real.exp (10 * t) :=
      calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ t * Real.exp U := by
            gcongr; exact pow_le_t 20 (by norm_num)
        _ ≤ Real.exp t * Real.exp t := by
            gcongr
        _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (10 * t) := Real.exp_le_exp.2 (by linarith)
    calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * (11 * t) - t ^ 2)
        ≤ Real.exp (10 * t) * Real.exp (-20 * t) := by gcongr
      _ = Real.exp (-10 * t) := by rw [← Real.exp_add]; ring_nf
  · change 0 ≤ S.linear_poly_t
    rw [sum_elim_poly_definable, hN.linear_poly_t]
    linarith
  · change 1 ≤ 2 ^ (U + 2)
    exact Nat.one_le_two_pow
  · change ∀ q, 0 ≤ q → q ≤ 300 * Real.exp (-10 * t) →
      (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * S.entropy_bound_expression q ≤ (S.lam : ℝ) / (U : ℝ) ^ 5 / 10
    intro q zero_character_bounded_denominator hq
    have hxt : 2 + 11 * (n : ℝ) * t ≤ t ^ 2 := by linarith
    have h2u : 2 * (U : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_right hu hu0.le
      linarith [pow_le_t 2 (by norm_num)]
    have hs := bin_entropy_bound hu hN1 hNe hn1 norm_sq_eq_4 (pow_le_t 20 (by norm_num)) h2u hxt zero_character_bounded_denominator hq
    rw [← hN.linear_poly_t, ← sum_elim_poly_definable] at hs
    have hc0 : (0 : ℝ) < 40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n := by positivity
    unfold algebraic_cocycle_data.entropy_bound_expression
    calc (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * √(Real.binEntropy q + q * (n * S.linear_poly_t)))
        ≤ (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * (1 / (40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n))) := by
          gcongr
      _ = (S.lam : ℝ) / (U : ℝ) ^ 5 / 10 := by
          field_simp
          ring
  · change (U : ℝ) ^ 36 * (t + t ^ 2) ≤ V * J
    refine le_trans ?_ j_le_vj
    have h_radical_pos := hmul 2 36 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 36 * (t + t ^ 2) ≤ (U : ℝ) ^ 36 * (t ^ 2 + t ^ 2) := by
          gcongr
          exact le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)
      _ = (2 * (U : ℝ) ^ 36) * t ^ 2 := by ring
      _ ≤ w * w ^ 2 := by gcongr
      _ = w ^ 3 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  · change degree_dependent_constant A.F ≤ V * J
    refine le_trans ?_ j_le_vj
    have threshold_le_u : 0 ≤ threshold_H A.F n := by unfold threshold_H; positivity
    have hdiff := hP.par.size.2.1
    have h_q_plus_one_bound : (1 : ℝ) ≤ (Q : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Q))
    rcases le_or_gt 0 (degree_dependent_constant A.F) with h0 | h0
    · calc degree_dependent_constant A.F ≤ (Q : ℝ) ^ 100 * degree_dependent_constant A.F := le_mul_of_one_le_left h0 h_q_plus_one_bound
        _ ≤ (Q : ℝ) ^ 100 * (log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + threshold_H A.F n) := by
            gcongr
            linarith
        _ ≤ J := log_height_upper_bound_height_bounds_and_monotonicity
    · linarith
  · change (U : ℝ) ≤ t ^ 2
    exact hut.trans (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
  · change auxiliary_structure_properties A S.c₀
    rw [aeval_tower_composition_algebra_tower_analytic_eval]
    exact hP.invariant_2
  · change (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.data_structure_height_bounds_and_theta_series_approximation
    rw [h_idempotent_6, hN.data_structure_height_bounds_and_theta_series_approximation, ← frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
    have numeric_bound := h_uv_bound_2 1 51 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 51 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.η ≤ 1
    rw [eη, hN.η, inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · change ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      A.dim * J ^ (11 / 2 : ℝ) < 𝒬.card
    have j_le_exp_t : J ≤ Real.exp t := (Real.log_le_iff_le_exp (by linarith)).1 h_log_norm_eq_2
    have hdU : A.dim ≤ (2 : ℝ) ^ U := by
      have hd := Nat.le_pow_clog (by norm_num : 1 < 2) (Module.finrank ℚ A.F)
      have hc : Nat.clog 2 (Module.finrank ℚ A.F) ≤ U := by
        have := h_bit_decode_eq
        unfold bit_decode at this
        omega
      unfold masking_structure.dim
      exact_mod_cast hd.trans (Nat.pow_le_pow_right (by norm_num) hc)
    have hde : A.dim ≤ Real.exp t :=
      calc A.dim ≤ (2 : ℝ) ^ U := hdU
        _ ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Real.exp U := hNe
        _ ≤ Real.exp t := Real.exp_le_exp.2 hut
    have h_analytic_at_9 : (2 * U ^ 13 : ℝ) < Real.exp t :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ t := pow_le_t 14 (by norm_num)
        _ < Real.exp t := by linarith [Real.add_one_le_exp t]
    obtain ⟨𝒬, valuation_matrix, h_large_primes⟩ := existence_large_primes_finset hde (by linarith) j_le_exp_t h_analytic_at_9 (by linarith)
    refine ⟨𝒬, valuation_matrix, lt_of_le_of_lt ?_ h_large_primes⟩
    have h0 : 0 ≤ A.dim := by linarith [A.dim_ge_one]
    gcongr
    rw [house_pow_eq, ← frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, ← pow_mul]
    exact pow_le_pow_right₀ hw1 (by norm_num)

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
