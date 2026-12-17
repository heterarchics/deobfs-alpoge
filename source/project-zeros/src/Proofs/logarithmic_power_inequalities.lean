module

public import Proofs.siegel_lemma_conditions
public import Proofs.grid_weighted_sums
public import Proofs.unbounded_heights_exist
public import Proofs.galois_field_nonempty
public import Proofs.galois_valuation_combining
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.galois_field_asymptotic
public import Proofs.c0_upper_bound_exists

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable.main_existence_growth_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

namespace logarithmic_power_inequalities

theorem log_bound_by_linear_logarithmic_power_inequalities (B : ℝ) : ∀ᶠ x : ℝ in Filter.atTop, 2 * |B| * Real.log x ≤ x := by
  have h2 : (0 : ℝ) < 2 * |B| + 1 := by positivity
  have h := Real.isLittleO_log_id_atTop.bound (c := 1 / (2 * |B| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hl, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
  have h3 : (2 * |B| + 1) * Real.log x ≤ x := by
    calc (2 * |B| + 1) * Real.log x ≤ (2 * |B| + 1) * (1 / (2 * |B| + 1) * x) :=
          mul_le_mul_of_nonneg_left hx h2.le
      _ = x := by field_simp
  nlinarith

theorem sub_pow_mono {T : ℝ} (hT : 1 ≤ T) {i j : ℕ} (h : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ hT h

theorem eq_toReal (T : ℝ) (c : ℕ) : ((T ^ c)⁻¹ / T) ^ 4 = (T ^ ((c + 1) * 4))⁻¹ := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]

theorem bound_v_times_T {T x v : ℝ} (hT : 1 ≤ T) (h_prod_ne_zero : x ≤ T) (a : ℕ) (boolean_component_weight : v ≤ T ^ a * x) :
    v * T ≤ T ^ (a + 2) := by
  have h1 : T ^ a * x ≤ T ^ a * T := mul_le_mul_of_nonneg_left h_prod_ne_zero (by positivity)
  calc v * T ≤ T ^ a * T * T := mul_le_mul_of_nonneg_right (boolean_component_weight.trans h1) (by linarith)
    _ = T ^ (a + 2) := by ring

end logarithmic_power_inequalities

theorem main_existence_bound_main_existence_growth_bound (w₀ : main_construction_data_additive_combinatorics_sieve L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (h : ℝ),
      w.tomasking_structure = w₀.tomasking_structure ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → galois_siegel_lemma_conditions w c B x sc h') ∧
      ∀ g : Parameters, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.scaled_approximation_condition_field_sieve_construction c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  classical
  obtain ⟨d, hd⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = 5 * c + c' + 4 := ⟨_, rfl⟩
  obtain ⟨cm, preservation⟩ : ∃ n : ℕ, n = c + c' := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (a + 2) * cm := ⟨_, rfl⟩
  obtain ⟨filtration_conjugation_approximation, l_x_prime_eq⟩ : ∃ n : ℕ, n = (W + c) * 20 + W * c := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = filtration_conjugation_approximation + cm * (d + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c * (E + 3 * d * cm) + 1 := ⟨_, rfl⟩
  have implies_sum_bounds : 1 ≤ W := by
    have : 0 < (a + 2) * cm := Nat.mul_pos (by omega) (by omega)
    omega
  have h_pow_le_pow_48 : (W + c) * 20 ≤ filtration_conjugation_approximation := by rw [l_x_prime_eq]; exact le_add_right le_rfl
  have w_continuous_on : W * c ≤ filtration_conjugation_approximation := by rw [l_x_prime_eq]; exact le_add_left le_rfl
  have h_w_le_lift : W ≤ filtration_conjugation_approximation := (by omega : W ≤ (W + c) * 20).trans h_pow_le_pow_48
  have hLE : filtration_conjugation_approximation ≤ E := by rw [hE]; exact le_add_right le_rfl
  have w_le_e : W ≤ E := h_w_le_lift.trans hLE
  have coeff_map_2 : c * cm * (3 * d) ≤ A := by rw [hA]; nlinarith [Nat.zero_le (c * E)]
  obtain ⟨B', C, valuation_compat_3, volume_real_thin_eq⟩ := galois_field_asymptotic_existence L (A := (A : ℝ)) (by exact_mod_cast (by omega : 0 < A))
  obtain ⟨h_upper_bound_18, upper_bound_exists, h_upper_bound_17, h_closed_bound⟩ := w₀.tomasking_structure.exists_upper_bound_for_c0 C
  let w₁ : main_construction_data_additive_combinatorics_sieve L := { w₀ with supported_by_K_only := h_upper_bound_18, m0 := upper_bound_exists, entropy_admissible := h_closed_bound }
  have hw₁ : C ≤ w₁.supported_by_K_only := h_upper_bound_17
  obtain ⟨nested_bool_fin_sum_type, hBt⟩ : ∃ r : ℝ, r = |B'| + 1 + ((c * a : ℕ) : ℝ) := ⟨_, rfl⟩
  have h_nested_sum_nonneg : 0 ≤ nested_bool_fin_sum_type := by rw [hBt]; positivity
  refine ⟨nested_bool_fin_sum_type, ?_⟩
  filter_upwards [volume_real_thin_eq w₁ hw₁, logarithmic_power_inequalities.log_bound_by_linear_logarithmic_power_inequalities nested_bool_fin_sum_type, Filter.eventually_ge_atTop (max 100 C),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (w₁.supported_by_K_only ^ 10) (Real.log 2))] with x hx nonvanishing_log_representation h_factor h_height_bound_23
  have beta_t_bound : (100 : ℝ) ≤ x := (le_max_left _ _).trans h_factor
  have hxC : C ≤ x := (le_max_right _ _).trans h_factor
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have log_support_bound : w₁.supported_by_K_only ^ 10 ≤ Real.log x := (le_max_left _ _).trans h_height_bound_23
  have linear_le_tower : Real.log 2 ≤ Real.log x := (le_max_right _ _).trans h_height_bound_23
  have h_last_bound_3 : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x ^ c := ⟨_, rfl⟩
  have h_prod_ne_zero : x ≤ T := by rw [hT]; exact le_self_pow₀ hx1 (by omega)
  have analytic_approx : 1 ≤ T := hx1.trans h_prod_ne_zero
  have valuation_subring_integral : 0 < T := by linarith
  have h_sc_lower_bound : 100 ≤ T := beta_t_bound.trans h_prod_ne_zero
  have h_x_sq_le_t : x ^ 2 ≤ T := by rw [hT]; exact pow_le_pow_right₀ hx1 hc
  obtain ⟨ζ, hζ⟩ : ∃ z : ℝ, z = (T ^ cm)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have zeta_nonneg : 0 ≤ ζ := by rw [hζ]; exact inv_nonneg.2 (pow_pos valuation_subring_integral _).le
  have h_power_le_zeta : x ^ (-((A : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [← hd]
    have moller_character_formula : (0 : ℝ) < 3 * d := by positivity
    have exp_nilpotent_intertiner : ((c * cm : ℕ) : ℝ) ≤ (A : ℝ) / (3 * d) := by
      rw [le_div_iff₀ moller_character_formula]; exact_mod_cast coeff_map_2
    calc x ^ (-((A : ℝ) / (3 * d))) ≤ x ^ (-((c * cm : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg exp_nilpotent_intertiner)
      _ = ζ := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast, hζ, hT, pow_mul]
  obtain ⟨w', ω, Y, hH, supported_by_k_3, -, of_target_result, hxm_last_condition, h_conj_condition, h_comp_diff, hΛ⟩ := hx ζ h_power_le_zeta hζ1
  rw [Real.rpow_natCast] at of_target_result
  rw [← hd] at hΛ
  have hxA : x ^ A = T ^ (E + 3 * d * cm) * x := by rw [hA, hT, ← pow_mul, pow_succ]
  have h_24 : T ^ E ≤ T ^ (E + 3 * d * cm) := logarithmic_power_inequalities.sub_pow_mono analytic_approx (by omega)
  have hYE : T ^ E ≤ (Y : ℝ) :=
    calc T ^ E ≤ T ^ (E + 3 * d * cm) * x := h_24.trans (le_mul_of_one_le_right (pow_pos valuation_subring_integral _).le hx1)
      _ = x ^ A := hxA.symm
      _ ≤ Y := of_target_result
  have h_exp_bound_33 : C * T ^ E ≤ (Y : ℝ) :=
    calc C * T ^ E ≤ x * T ^ (E + 3 * d * cm) := mul_le_mul hxC h_24 (pow_pos valuation_subring_integral _).le hx0.le
      _ = x ^ A := by rw [hxA]; ring
      _ ≤ Y := of_target_result
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := (one_le_pow₀ analytic_approx).trans hYE
  have log_height_nonneg : (0 : ℝ) < Y := by linarith
  have h_lambda_nonneg_2 : T ^ filtration_conjugation_approximation ≤ ω.Λ := by
    have hz : ζ ^ (d + 1) * T ^ E = T ^ filtration_conjugation_approximation := by
      rw [hζ, hE, inv_pow, ← pow_mul, pow_add, mul_comm (T ^ filtration_conjugation_approximation), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ valuation_subring_integral.ne'), one_mul]
    calc T ^ filtration_conjugation_approximation = ζ ^ (d + 1) * (C * T ^ E) / C := by
          rw [← hz, mul_div_assoc, mul_div_cancel_left₀ _ valuation_compat_3.ne']
      _ ≤ ζ ^ (d + 1) * Y / C :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_exp_bound_33 (pow_nonneg zeta_nonneg _)) valuation_compat_3.le
      _ ≤ ω.Λ := hΛ
  have hce : (T ^ c)⁻¹ ≤ 1 / T := by
    rw [one_div]
    exact inv_anti₀ valuation_subring_integral (by simpa using logarithmic_power_inequalities.sub_pow_mono analytic_approx (by omega : 1 ≤ c))
  have h_log_y_eq : Real.log (2 * (Y : ℝ)) ≤ nested_bool_fin_sum_type * Real.log x := by
    rw [Real.log_mul (by norm_num) log_height_nonneg.ne']
    have h1 : Real.log Y ≤ B' * Real.log x := by
      have := Real.log_le_log log_height_nonneg hxm_last_condition
      rwa [Real.log_rpow hx0] at this
    have h2 : B' * Real.log x ≤ |B'| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) h_last_bound_3
    have h3 : 0 ≤ ((c * a : ℕ) : ℝ) * Real.log x := mul_nonneg (Nat.cast_nonneg _) h_last_bound_3
    have h4 : nested_bool_fin_sum_type * Real.log x = |B'| * Real.log x + Real.log x + ((c * a : ℕ) : ℝ) * Real.log x := by
      rw [hBt]; ring
    linarith
  have hn : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one hx0.le; linarith
  have log_height_bound_9 : ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ T := by
    have log_two_y_nonneg : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
    calc ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ (2 * x) * (nested_bool_fin_sum_type * Real.log x) :=
          mul_le_mul hn h_log_y_eq log_two_y_nonneg (by linarith)
      _ = x * (2 * |nested_bool_fin_sum_type| * Real.log x) := by rw [abs_of_nonneg h_nested_sum_nonneg]; ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left nonvanishing_log_representation hx0.le
      _ = x ^ 2 := by ring
      _ ≤ T := h_x_sq_le_t
  let sc : sieve_parameter_context :=
    { ω := ω, n := ⌈x⌉₊, T := T, e := (T ^ c)⁻¹, τ := ((T ^ c)⁻¹ / T) ^ 4, G := T ^ W, lo := Y,
      Y := 2 * Y, scaled_component_has := h_comp_diff, n_at_least_one := Nat.ceil_pos.2 hx0, log_bound_34 := log_height_bound_9, sc_T_lower_bound := h_sc_lower_bound,
      t_upper_bound := by simpa using logarithmic_power_inequalities.sub_pow_mono analytic_approx implies_sum_bounds, chain_edge_lengths_positive := inv_pos.2 (pow_pos valuation_subring_integral c), linear_log_cubic_bound := hce,
      tau_positive_2 := pow_pos (div_pos (inv_pos.2 (pow_pos valuation_subring_integral c)) valuation_subring_integral) 4, tau_le_bound_2 := le_rfl,
      scale_bound := by
        rw [div_inv_eq_mul, ← pow_add, ← pow_mul]
        exact (logarithmic_power_inequalities.sub_pow_mono analytic_approx h_pow_le_pow_48).trans h_lambda_nonneg_2 }
  have h_intro_37 : ∀ v : ℝ, T ^ a ≤ v → v ≤ T ^ a * x → ∀ k : ℕ, k ≤ cm → (v * T) ^ k ≤ T ^ W := by
    intro v hv1 global_presentation_existence_conjecture_trivial k hk
    have cons_le_sum_pairs : 0 ≤ v := (pow_pos valuation_subring_integral a).le.trans hv1
    calc (v * T) ^ k ≤ (T ^ (a + 2)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg cons_le_sum_pairs valuation_subring_integral.le) (logarithmic_power_inequalities.bound_v_times_T analytic_approx h_prod_ne_zero a global_presentation_existence_conjecture_trivial) k
      _ = T ^ ((a + 2) * k) := by rw [← pow_mul]
      _ ≤ T ^ W := logarithmic_power_inequalities.sub_pow_mono analytic_approx (by rw [hW]; exact Nat.mul_le_mul_left _ hk)
  have h_v_tau_zero : ∀ v : ℝ, T ^ a ≤ v → 100 * T * v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := by
    intro v hv1
    rw [logarithmic_power_inequalities.eq_toReal]
    have hp : 100 * T * T ^ ((c + 1) * 4) ≤ v := by
      calc 100 * T * T ^ ((c + 1) * 4) ≤ T * T * T ^ ((c + 1) * 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_sc_lower_bound valuation_subring_integral.le) (pow_pos valuation_subring_integral _).le
        _ = T ^ ((c + 1) * 4 + 2) := by ring
        _ ≤ T ^ a := logarithmic_power_inequalities.sub_pow_mono analytic_approx (by omega)
        _ ≤ v := hv1
    have cons_le_sum_pairs : 0 < v := lt_of_lt_of_le (pow_pos valuation_subring_integral a) hv1
    rw [← div_eq_mul_inv, div_le_iff₀ cons_le_sum_pairs, ← div_eq_inv_mul, le_div_iff₀ (pow_pos valuation_subring_integral _)]
    linarith
  have h_pow_le_21 : ∀ v : ℝ, T ^ a ≤ v → v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := fun v hv1 => by
    have := h_v_tau_zero v hv1
    have cons_le_sum_pairs : 0 ≤ v⁻¹ := inv_nonneg.2 ((pow_pos valuation_subring_integral a).le.trans hv1)
    have h2 : v⁻¹ ≤ 100 * T * v⁻¹ := by nlinarith
    linarith
  have h_pow_eq_one : ∀ k : ℕ, k ≤ cm → ζ ≤ (T ^ k)⁻¹ := fun k hk => by
    rw [hζ]; exact inv_anti₀ (pow_pos valuation_subring_integral k) (logarithmic_power_inequalities.sub_pow_mono analytic_approx hk)
  have hfl : ⌊(Y : ℝ)⌋₊ = Y := Nat.floor_natCast Y
  have h_decomp_8 : ∀ k : ℕ, k ≤ cm → w'.field_approximation_condition_field_sieve_construction ω ⌊(Y : ℝ)⌋₊ (T ^ k)⁻¹ := fun k hk => by
    rw [hfl]; exact main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w' (h_pow_eq_one k hk) h_conj_condition
  have h_pair_monotone : w'.supported_by_K_only ^ 10 ≤ Real.log x := by rw [supported_by_k_3]; exact log_support_bound
  have hlo : (Y : ℝ) = ((⌊(Y : ℝ)⌋₊ : ℕ) : ℝ) := by rw [hfl]
  refine ⟨w', sc, T ^ a, hH, hT, rfl, rfl, one_le_pow₀ analytic_approx, ?_, ?_, ?_⟩
  · rw [hT, ← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hBt]; linarith [abs_nonneg B'])
  · intro h' norm_le_one_2 h_infimum
    have house_pow_le_pow_house := h_intro_37 h' norm_le_one_2 h_infimum c (by omega)
    exact
      { sc_T_lower_bound := le_of_eq hT.symm
        n_eq := rfl
        linear_log_cubic_bound := le_rfl
        h_inv_le_tau := h_pow_le_21 h' norm_le_one_2
        t_bound := h_v_tau_zero h' norm_le_one_2
        t_pow_le_h := (logarithmic_power_inequalities.sub_pow_mono analytic_approx (by omega : c ≤ a)).trans norm_le_one_2
        lower_endpoint_bound := house_pow_le_pow_house.trans ((logarithmic_power_inequalities.sub_pow_mono analytic_approx w_le_e).trans hYE)
        scale_bound := house_pow_le_pow_house.trans ((logarithmic_power_inequalities.sub_pow_mono analytic_approx h_w_le_lift).trans h_lambda_nonneg_2)
        lo_is_nat_floor := hlo
        thin := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.existence_of_cover_bound w' (h_decomp_8 c (by omega))
        Y_sandwich_bound := le_rfl
        log_y_bound_4 := h_log_y_eq
        threshold_bound_5 := house_pow_le_pow_house
        sieve_bound_2 := by
          show (T ^ W) ^ c ≤ ω.Λ
          rw [← pow_mul]
          exact (logarithmic_power_inequalities.sub_pow_mono analytic_approx w_continuous_on).trans h_lambda_nonneg_2
        field_sieve_condition := h_decomp_8 c (by omega)
        bound_le_S := h_pair_monotone }
  · intro g hg1 hg2 hK exp_nilpotent_intertiner
    have house_pow_le_pow_house := h_intro_37 g.β hg1 hg2 c' (by omega)
    refine ⟨⟨⟨hK, exp_nilpotent_intertiner, (logarithmic_power_inequalities.sub_pow_mono analytic_approx (by omega : c' ≤ a)).trans hg1,
        house_pow_le_pow_house.trans ((logarithmic_power_inequalities.sub_pow_mono analytic_approx w_le_e).trans hYE),
        house_pow_le_pow_house.trans ((logarithmic_power_inequalities.sub_pow_mono analytic_approx h_w_le_lift).trans h_lambda_nonneg_2), hlo,
        main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.existence_of_cover_bound w' (h_decomp_8 c' (by omega)), le_rfl⟩, h_decomp_8 c' (by omega), ?_⟩,
      house_pow_le_pow_house, h_pow_le_21 g.β hg1⟩
    calc w'.supported_by_K_only ^ 10 ≤ Real.log x := h_pair_monotone
      _ ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      _ ≤ T := h_prod_ne_zero

end spectral_character_approximation.prime_sum_bounded_measurable.main_existence_growth_bound
