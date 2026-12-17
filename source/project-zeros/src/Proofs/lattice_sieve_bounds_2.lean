module
public import Proofs.uniform_constant_bound
public import Proofs.action_closeness_bounds
public import Proofs.lattice_smul_bound
public import Proofs.smoothness_approximation_existence
public import Proofs.normed_cone_zero_bounds
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

namespace approximation_lattice_bounds

theorem bound_approximation_lattice_bounds {T τ S : ℝ} (hT : 100 ≤ T) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ 2 / T) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    sqrt_three_tau_power_plus_tau_h τ S ≤ 2 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_t_pos_2 : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt valuation_subring_integral
  have pfaffian_as_determinant_of_submatrix : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_sqrt_pos_2 : 0 < √T := by linarith
  have h_ramsey_bound : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg valuation_subring_integral, ← Real.sqrt_eq_rpow, div_le_iff₀ h_t_pos_2]
    calc (2 : ℝ) ≤ √T := pfaffian_as_determinant_of_submatrix
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h_sqrt_pos_2.ne', hsq]
  have h_cont_within : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans h_ramsey_bound
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow g_nonzero_tau h_cont_within (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul valuation_subring_integral]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS g_nonzero_tau
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_cont_within (Real.rpow_nonneg valuation_subring_integral _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add h_t_pos_2 _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have house_pow_le_pow_house : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
  have hk : sqrt_three_tau_power_plus_tau_h τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold sqrt_three_tau_power_plus_tau_h
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, house_pow_le_pow_house]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.rpow_nonneg valuation_subring_integral _))
  exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)) (by norm_num))

theorem varpi_positive_and_lower_bound (sc : sieve_parameter_context) (g : Parameters) {ϖ : ℝ} (i₀ : ℕ) (hT : 2500 ≤ sc.T)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (term_dkpmwk : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 1000 / ϖ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
  have valuation_subring_integral : 0 ≤ sc.T := by linarith
  have h_t_pos_2 : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hβ := g.beta_pos_x
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have h_aux_2 : 2 / 5 * g.β ≤ ϖ := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left hex hβ.le
    linarith
  have v_positive : 0 < ϖ := lt_of_lt_of_le (by positivity) h_aux_2
  refine ⟨v_positive, ?_⟩
  have h1 : 1000 / ϖ ≤ 2500 * g.β⁻¹ := by
    calc 1000 / ϖ ≤ 1000 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h_aux_2
      _ = 2500 * g.β⁻¹ := by field_simp; ring
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.linear_log_cubic_bound valuation_subring_integral
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral) h2 4
  have h4 : 2500 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos h_t_pos_2 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    linarith [mul_le_mul_of_nonneg_right hT h7.le]
  have h5 : (sc.T ^ 7)⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg valuation_subring_integral, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have reduction_coordinate_height_dichotomy := sc.tau_le_bound_2
  linarith

theorem power_bound_from_exponent {Θ T : ℝ} {C j : ℕ} (hΘ : 1 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ (1000 * C) ≤ T) (hj : j ≤ C) :
    Θ ^ j ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ j := by positivity
  have h1 : (Θ ^ j) ^ 1000 ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by omega)).trans h_scaled_bound_le_threshold
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast h0 (by norm_num)] at h2
  convert h2 using 2
  norm_num

end approximation_lattice_bounds

open approximation_lattice_bounds in
theorem main_existence_result_lattice_sieve_indicator_bounds : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {ε Θ : ℝ} {κ m N q' : ℕ} [NeZero N] [NeZero q']
      {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {ϖ : ℝ≥0} {R i₀ kl uniform_zero_bound : ℕ},
    main_hypothesis_bundle_main_sieve_estimate c sc g → zmod_equidistribution_main.sieve_condition sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (lifted_eval 𝓔 N) →
    (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ m → (q' : ℝ) * sc.T ^ c ≤ N →
    matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (zmod_equidistribution_main.sieve_decay_power sc 7) →
    ∀ ζ : ∀ β : is_norm_on_R2 κ 0, structure_with_cell_distance_bound w sc q' (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound β), (∀ β, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ β)) →
    Le (add_zmod_contribution (k := 0) 𝓔 N (N₁ := q')) (filter_refinement (w := w) 𝓔 N ϖ R)
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ((m - 0 : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.smul ((4 * m + 0 : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ β).toapproximation_data_field_sieve_construction)))
      (C₁ * ((m + 1) * zmod_equidistribution_main.sieve_decay_power sc 7)) := by
  obtain ⟨computable_surjection_class, h_uniform_bound⟩ := uniform_le_bound_with_constants
  refine ⟨4 * computable_surjection_class + 208, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m N q' _ _ 𝓔 ϖ R i₀ kl uniform_zero_bound parameter_constraints_main h_omega_tends_zero hε hκ h_m_le_theta kappa_le_theta hΘ h_c_le_theta h_scaled_bound_le_threshold hϖ hR1 valuation_compat
    hinj homogeneous_poly_eval_bound_galois_valuation_analytic_structure log_bound_26 h_degree_le_n h_cs_plus_le_theta hm hq' infimum_related_value ζ hζ
  have h_mv_poly_subst_adjoin : 8 ≤ C := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have t_lower_bound_2 : (2500 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2500 : ℝ) ≤ 10 ^ 4).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num) : (10 : ℝ) ^ 4 ≤ 10 ^ 5000)) h_omega_tends_zero.1
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have spec_seven : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := Real.rpow_nonneg valuation_subring_integral _
  have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
  have h_log_abs_norm : Real.log sc.T ≤ Θ := (Real.log_le_log h_t_pos_2 (h_continuous_3.trans h_degree_le_n)).trans log_bound_26
  have hS : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) := approximation_lattice_bounds.power_bound_from_exponent h_defect_lower_bound h_cs_plus_le_theta le_rfl
  have last_arg : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa using approximation_lattice_bounds.power_bound_from_exponent (j := 1) h_defect_lower_bound h_cs_plus_le_theta (by omega)
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := approximation_lattice_bounds.power_bound_from_exponent h_defect_lower_bound h_cs_plus_le_theta (by omega)
  have h_tower_bound_2 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul kappa_le_theta (by linarith) (by positivity) (by linarith)
    have e2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      have : Θ + 1 ≤ Θ * Θ := by nlinarith only [hΘ]
      calc Θ * (Θ + 1) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 3 := by ring
    linarith
  have h_log_prod_eq : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := log_bound_26.trans last_arg
  have hF : 100 ≤ ⌊sc.T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have spectrum_map_composition_2 : (1 : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊sc.T⌋₊ by omega)
  have h_obtain_5 : (⌊sc.T⌋₊ : ℝ) ≤ sc.T := Nat.floor_le valuation_subring_integral
  have h_mem_t_2 : sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one sc.T
    linarith
  obtain ⟨modulus_exponent_shifted, h_cast_left⟩ : ∃ modulus_exponent_shifted : ℕ, modulus_exponent_shifted = q' * ⌊sc.T⌋₊ ^ 8 := ⟨_, rfl⟩
  have h_filter_nonzero : modulus_exponent_shifted ≠ 0 := by rw [h_cast_left]; exact mul_ne_zero (NeZero.ne q') (pow_ne_zero _ (by omega))
  have : NeZero modulus_exponent_shifted := ⟨h_filter_nonzero⟩
  have filter_prop_eq : (modulus_exponent_shifted : ℝ) = q' * (⌊sc.T⌋₊ : ℝ) ^ 8 := by rw [h_cast_left]; push_cast; ring
  have h_filter_times_t4_le_n : (modulus_exponent_shifted : ℝ) * sc.T ^ 4 ≤ N := by
    rw [filter_prop_eq]
    have a1 : (⌊sc.T⌋₊ : ℝ) ^ 8 ≤ sc.T ^ 8 := pow_le_pow_left₀ (by positivity) h_obtain_5 8
    have a2 : sc.T ^ 12 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    calc (q' : ℝ) * (⌊sc.T⌋₊ : ℝ) ^ 8 * sc.T ^ 4 ≤ q' * sc.T ^ 8 * sc.T ^ 4 := by gcongr
      _ = q' * sc.T ^ 12 := by ring
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left a2 zero_character_bounded_denominator
      _ ≤ N := hq'
  have h_log_le_theta : Real.log modulus_exponent_shifted ≤ Θ := by
    have h_min_invariant : (1 : ℝ) ≤ modulus_exponent_shifted := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_filter_nonzero
    have : (modulus_exponent_shifted : ℝ) ≤ N := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ analytic_approx : (1 : ℝ) ≤ sc.T ^ 4) (by linarith : (0 : ℝ) ≤ modulus_exponent_shifted)
      linarith
    exact (Real.log_le_log (by linarith) this).trans log_bound_26
  have algebra_map_injective : Function.Injective (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted) := by
    intro x y hxy
    have hx0 := Finset.mem_singleton.mp x.1.2
    have hy0 := Finset.mem_singleton.mp y.1.2
    refine Prod.ext (Subtype.ext (hx0.trans hy0.symm)) (funext fun α => ?_)
    have h := congrFun hxy α
    simp only [lifted_eval, hx0, hy0, Pi.zero_apply, mul_zero, zero_add, Nat.cast_inj] at h
    exact ZMod.val_injective _ h
  have hB0 : ∀ x α, |(lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted x α : ℝ)| ≤ modulus_exponent_shifted := by
    intro x α
    have hx0 := Finset.mem_singleton.mp x.1.2
    simp only [lifted_eval, hx0, Pi.zero_apply, mul_zero, zero_add, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  have third_component_4 : ∀ v, Le (add_residue_contribution 𝓔 N ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))
      (matrix_word_data.perturbed_element_construction (dimension_gap m 0 v) id (make_filter_object (w := w) 0 v (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted))) (zmod_equidistribution_main.sieve_decay_power sc 7) :=
    fun v => le_act_composition_bound h_omega_tends_zero (by omega) hinj algebra_map_injective hB0 h_filter_times_t4_le_n h_log_prod_eq h_tower_bound_2 v
  obtain ⟨v_positive, h_finrank_bound_4⟩ := approximation_lattice_bounds.varpi_positive_and_lower_bound sc g i₀ t_lower_bound_2 hϖ parameter_constraints_main.1.2
  have h_aux_2 : 0 < ϖ := by exact_mod_cast v_positive
  have ho : 100 / (ϖ : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 7 :=
    (div_le_div_of_nonneg_right (by norm_num) v_positive.le).trans h_finrank_bound_4
  have t_inv_span_singleton : (sc.T)⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hmono : ∀ {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {C_valuation_submodule_constructions_2 : ℝ},
      matrix_word_data.approximable_by_ball y C_valuation_submodule_constructions_2 (sc.T)⁻¹ → matrix_word_data.approximable_by_ball y C_valuation_submodule_constructions_2 (zmod_equidistribution_main.sieve_decay_power sc 7) :=
    fun h X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans t_inv_span_singleton⟩
  have coeff_filter_shifted_2 : ∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) ((R : ℝ) / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 7) :=
    fun v => hmono (approximation_lattice_bounds.lattice_smul_bound hΘ kappa_le_theta h_m_le_theta hm h_mv_poly_subst_adjoin h_c_le_theta v_positive hR1 hinj homogeneous_poly_eval_bound_galois_valuation_analytic_structure log_bound_26 h_log_abs_norm v)
  obtain ⟨ideal_restriction_norm_bound, nonneg_product_13, R₀, coeff_in_filter_shifted⟩ := approximation_lattice_bounds.smoothness_and_approximation_existence (w := w) (sc := sc) (κ := κ) (m := m) (modulus_exponent_shifted := modulus_exponent_shifted)
    hΘ kappa_le_theta h_m_le_theta h_mv_poly_subst_adjoin v_positive hR1 h_log_le_theta h_log_abs_norm
  obtain ⟨h_eventually_bound, h_height_bound_14⟩ := approximation_lattice_bounds.main_approximation_and_le_bound (w := w) (sc := sc) (g := g) (κ := κ) (modulus_exponent_shifted := modulus_exponent_shifted) (N₁ := q')
    (R := R) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) h_aux_2 h_finrank_bound_4
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (0 + 1) * q' : ℕ) : ℝ) / modulus_exponent_shifted := ⟨_, rfl⟩
  have h_pos_2 : (0 : ℝ) < modulus_exponent_shifted := by exact_mod_cast Nat.pos_of_ne_zero h_filter_nonzero
  have g_nonzero_tau : 0 ≤ τ := by rw [hτ]; positivity
  have tau_n_le_inv_j : ((κ * (0 + 1) * q' : ℕ) : ℝ) ≤ τ * modulus_exponent_shifted := by rw [hτ]; exact (div_mul_cancel₀ _ h_pos_2.ne').ge
  have h_kappa_le_floor : (κ : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by
    have h_kappa_le_sc_t : (κ : ℝ) ≤ sc.T := kappa_le_theta.trans ((le_self_pow₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold)
    exact_mod_cast Nat.le_floor h_kappa_le_sc_t
  have reindexed_eq_t : τ ≤ 2 / sc.T := by
    rw [hτ, div_le_div_iff₀ h_pos_2 h_t_pos_2, filter_prop_eq]
    push_cast
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h_floor_sq_le_pow8 : (⌊sc.T⌋₊ : ℝ) ^ 2 ≤ (⌊sc.T⌋₊ : ℝ) ^ 8 := pow_le_pow_right₀ spectrum_map_composition_2 (by norm_num)
    have e1 : (κ : ℝ) * sc.T ≤ (⌊sc.T⌋₊ : ℝ) * (2 * (⌊sc.T⌋₊ : ℝ)) :=
      mul_le_mul h_kappa_le_floor h_mem_t_2 valuation_subring_integral (by positivity)
    have e2 : (κ : ℝ) * sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) ^ 8 := by nlinarith only [e1, h_floor_sq_le_pow8]
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left e2 zero_character_bounded_denominator
    linarith
  have hτ1 : τ ≤ 1 := reindexed_eq_t.trans (by rw [div_le_one h_t_pos_2]; linarith)
  have hk := approximation_lattice_bounds.bound_approximation_lattice_bounds hT g_nonzero_tau reindexed_eq_t hS
  have h := h_uniform_bound (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := 0) (N := N) (modulus_exponent_shifted := modulus_exponent_shifted) (N₁ := q')
    (𝓔 := 𝓔) (finset_input := ({0} : Finset (is_norm_on_R2 κ 0 → ℤ))) (ϖ := ϖ) (R := R) (R₀ := R₀) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound)
    (δ := zmod_equidistribution_main.sieve_decay_power sc 7) (δ' := zmod_equidistribution_main.sieve_decay_power sc 7) (o := zmod_equidistribution_main.sieve_decay_power sc 7) (e := zmod_equidistribution_main.sieve_decay_power sc 7) (S := Θ ^ C) (τ := τ)
    h_omega_tends_zero (by omega) h_aux_2 ho hS hinj algebra_map_injective (Finset.singleton_nonempty 0) coeff_filter_shifted_2 (fun v => hmono (ideal_restriction_norm_bound v))
    (fun v => hmono (nonneg_product_13 v)) spec_seven spec_seven spec_seven third_component_4 infimum_related_value g_nonzero_tau hτ1 tau_n_le_inv_j (hmono coeff_in_filter_shifted) h_eventually_bound ζ hζ (h_height_bound_14 ζ)
  refine matrix_word_data.le_monotone_in_delta h ?_
  have ceiling_quotient_formula : 100 * (m : ℝ) * sqrt_three_tau_power_plus_tau_h τ (Θ ^ C) ≤ 100 * m * (2 * zmod_equidistribution_main.sieve_decay_power sc 7) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have g1 : 0 ≤ (m : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 7 := by positivity
  have g2 : 0 ≤ (computable_surjection_class : ℝ) * ((m : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 7) := by positivity
  push_cast
  linarith only [ceiling_quotient_formula, g1, g2, spec_seven]

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds
