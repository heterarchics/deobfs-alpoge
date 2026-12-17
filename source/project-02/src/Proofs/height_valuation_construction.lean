import Proofs.valuation_ideal_multiplicity

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

namespace valuation_height_bounds_6

variable {F : Type} [Field F] [NumberField F]

variable {x : F} {θ : ℝ} {a b : 𝓞 F} {r : ℕ} {f : combinatorial_data_structure r} {S : Finset (HeightOneSpectrum (𝓞 F))}
  {m y : HeightOneSpectrum (𝓞 F) → ℕ}

theorem height_one_sum_bound_valuation_height_bounds_9 (hB : transcendental_extension_setup x θ a b) {g : HeightOneSpectrum (𝓞 F) → ℕ}
    (hg : ∀ v ∈ S, g v ≤ 2 * to_fin_conversion v (a * b * (a + b))) :
    ∑ v ∈ S, (g v : ℝ) * top_val v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have top_val_eq : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ top_val v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have habc := log_absnorm_le_height h0
  have l_ne_one := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.height_submultiplicative_main F (a * b) (a + b)).1
  have linear_le_tower := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.height_submultiplicative_main F a b).1
  obtain ⟨la, lb, lc, -⟩ := hB.le
  calc ∑ v ∈ S, (g v : ℝ) * top_val v ≤ ∑ v ∈ S, 2 * ((to_fin_conversion v (a * b * (a + b)) : ℝ) * top_val v) := by
        refine Finset.sum_le_sum fun v frame_derivative_formula => ?_
        have h7 : (g v : ℝ) ≤ 2 * (to_fin_conversion v (a * b * (a + b)) : ℝ) := by exact_mod_cast hg v frame_derivative_formula
        nlinarith [top_val_eq v]
    _ = 2 * ∑ v ∈ S, (to_fin_conversion v (a * b * (a + b)) : ℝ) * top_val v := by rw [Finset.mul_sum]
    _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
        have := sum_valuations_le_log_absnorm h0 S
        nlinarith

theorem e_surjective_onto_constant (hP : approximate_element_in_ideal) (hB : transcendental_extension_setup x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ to_fin_conversion v (![a, b, a + b] f.build_frame) = to_fin_conversion v (![b, a, a] f.build_frame) + m v ∧
      tendsto_cubic_bound f (m v) (different_multiplicity v) (y v)) :
    ∃ π : 𝓞 F, π ≠ 0 ∧ log_house π ≤ 7 * θ ∧ (∀ v ∈ S, to_fin_conversion v π = y v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ different_radical_ideal F → π ∈ v.asIdeal ^ j := by
  have hθ := theta_nonneg_flat_degree_bounds hB
  obtain ⟨-, h0⟩ := hB.eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have log_disc_le_degree_const := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).1
  choose ϖ h_varpi_ne_zero hϖ using fun v : HeightOneSpectrum (𝓞 F) => exists_uniformizer_with_abs_norm_inv v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : different_radical_ideal F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have top_val_eq : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ top_val v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have h_jacobian_bound : 0 ≤ Real.log (Ideal.absNorm (different_radical_ideal F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * top_val v + Real.log (Ideal.absNorm (different_radical_ideal F)) = W :=
    ⟨_, rfl⟩
  have h_w_nonneg : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (top_val_eq v)) h_jacobian_bound
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨z, norm_nonneg_z, h_witness_5, hz_bound, h_place_bound_2⟩ := hP F S (fun v => ϖ v ^ y v) (fun v => y v + 1) (different_radical_ideal F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  refine ⟨z, norm_nonneg_z, ?_, fun v frame_derivative_formula => ?_, hz_bound⟩
  ·
    have hcR := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).2.1
    have h_nonneg_7 : 0 ≤ W / finrank ℚ F := div_nonneg h_w_nonneg hd.le
    have h_indexed_eq : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * approximation_constant F * Real.exp (W / finrank ℚ F) := fun w => by
      simpa [map_one] using h_place_bound_2 w
    have h1 := height_bound_from_places_flat_main_constructions (by nlinarith [Real.one_le_exp h_nonneg_7]) h_indexed_eq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp] at h1
    have hsum : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * top_val v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
      have habc := log_absnorm_le_height h0
      have l_ne_one := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.height_submultiplicative_main F (a * b) (a + b)).1
      have linear_le_tower := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.height_submultiplicative_main F a b).1
      obtain ⟨la, lb, lc, -⟩ := hB.le
      calc ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * top_val v ≤ ∑ v ∈ S, 2 * ((to_fin_conversion v (a * b * (a + b)) : ℝ) * top_val v) := by
            refine Finset.sum_le_sum fun v frame_derivative_formula => ?_
            obtain ⟨hmem, hm, -, -, integrality_result, -⟩ := hS v frame_derivative_formula
            obtain ⟨-, -, -, -, bilinear_form_sub_left⟩ := approximation_properties_of_triple hB f.build_frame
            have h3 := height_one_spectrum_bound_triple_product hB v
            have h4 : 1 ≤ to_fin_conversion v (a * b * (a + b)) := (mem_ideal_pow_iff_le_val v h0 1).1 (by rwa [pow_one])
            have h5 := bilinear_form_sub_left v
            have reduction_coordinate_height_dichotomy : y v + 1 ≤ 2 * to_fin_conversion v (a * b * (a + b)) := by
              rcases le_max_iff.1 integrality_result with h | h <;> omega
            have h7 : ((y v + 1 : ℕ) : ℝ) ≤ 2 * (to_fin_conversion v (a * b * (a + b)) : ℝ) := by exact_mod_cast reduction_coordinate_height_dichotomy
            nlinarith [top_val_eq v]
        _ = 2 * ∑ v ∈ S, (to_fin_conversion v (a * b * (a + b)) : ℝ) * top_val v := by rw [Finset.mul_sum]
        _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
            have := sum_valuations_le_log_absnorm h0 S
            nlinarith
    have nonvanishing_log_representation := log_absnorm_bound (F := F)
    have h_prod_bound_3 : W / finrank ℚ F ≤ 6 * θ + 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
      rw [div_le_iff₀ hd, ← hW]
      nlinarith
    have log_approx_const_eq : Real.log (approximation_constant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
      unfold approximation_constant
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
        Real.log_pow]
      push_cast
      ring
    have log_le_id_2 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have reduction_coordinate_height_dichotomy : Real.log 3 + Real.log 2 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have bilinear_form_sub_left := hB.le.2.2.2
    unfold m3_bound_coefficient at bilinear_form_sub_left
    push_cast at bilinear_form_sub_left
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  ·
    have hc : ϖ v ^ y v ≠ 0 := pow_ne_zero _ (h_varpi_ne_zero v)
    have ho : to_fin_conversion v (ϖ v ^ y v) = y v := by rw [valuation_nat_pow_scales v (h_varpi_ne_zero v), hϖ v, mul_one]
    have := val_eq_of_approx v hc (by rw [ho]; exact h_witness_5 v frame_derivative_formula)
    rw [this.2, ho]

theorem existence_shifted_curve (hP : approximate_element_in_ideal) (hB : transcendental_extension_setup x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ to_fin_conversion v (![a, b, a + b] f.build_frame) = to_fin_conversion v (![b, a, a] f.build_frame) + m v ∧
      tendsto_cubic_bound f (m v) (different_multiplicity v) (y v)) (hs : f.shift = true) :
    ∃ A : 𝓞 F, ![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame ≠ 0 ∧
      log_house (![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame) ≤ 8 * θ ∧ log_house A ≤ 7 * θ ∧
      (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ different_radical_ideal F → A ∈ v.asIdeal ^ j) ∧
      ∀ v ∈ S, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ different_multiplicity v ∧ 0 < N ∧
          A - z ^ N ∈ v.asIdeal ^ (different_multiplicity v + 1)) ∧
        to_fin_conversion v (![b, a, a] f.build_frame) + 1 ≤ to_fin_conversion v (![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame) ∧
        to_fin_conversion v (![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame) ≤ to_fin_conversion v (![b, a, a] f.build_frame) + different_multiplicity v + 1 := by
  have hθ := theta_nonneg_flat_degree_bounds hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨h_last_bound, generator_difference, h_approx_prop_2, h_approx_property, -⟩ := approximation_properties_of_triple hB f.build_frame
  rcases S.eq_empty_or_nonempty with hS0 | ⟨v0, cons_le_sum_pairs⟩
  · subst hS0
    refine ⟨0, by rwa [zero_mul, sub_zero], by rw [zero_mul, sub_zero]; linarith, by rw [zero_valuation_height_bounds_9]; linarith,
      fun v _ j _ => Submodule.zero_mem _, fun v frame_derivative_formula => by simp at frame_derivative_formula⟩
  have hloc : ∀ v ∈ S, to_fin_conversion v (![a, b, a + b] f.build_frame) = to_fin_conversion v (![b, a, a] f.build_frame) := fun v frame_derivative_formula => by
    obtain ⟨-, hm, -, -, -, h_approx_cond_2⟩ := hS v frame_derivative_formula
    simp only [hs, if_true] at h_approx_cond_2
    rw [hm, h_approx_cond_2.1, add_zero]
  have hex : ∀ v ∈ S, ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ different_multiplicity v ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (different_multiplicity v + 1)) ∧ ![a, b, a + b] f.build_frame - c * ![b, a, a] f.build_frame ≠ 0 ∧
      to_fin_conversion v (![b, a, a] f.build_frame) + 1 ≤ to_fin_conversion v (![a, b, a + b] f.build_frame - c * ![b, a, a] f.build_frame) ∧
      to_fin_conversion v (![a, b, a + b] f.build_frame - c * ![b, a, a] f.build_frame) ≤ to_fin_conversion v (![b, a, a] f.build_frame) + different_multiplicity v + 1 :=
    fun v frame_derivative_formula => equal_valued_elements_refinement v (different_multiplicity v) h_last_bound generator_difference (hloc v frame_derivative_formula)
  choose! c h_choose_c h_tensor_nonzero hc1 norm_inv_two_complex_le_one using hex
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have log_disc_le_degree_const := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).1
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : different_radical_ideal F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have top_val_eq : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ top_val v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have h_jacobian_bound : 0 ≤ Real.log (Ideal.absNorm (different_radical_ideal F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((different_multiplicity v + 2 : ℕ) : ℝ) * top_val v +
      Real.log (Ideal.absNorm (different_radical_ideal F)) = W := ⟨_, rfl⟩
  have h_w_nonneg : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (top_val_eq v)) h_jacobian_bound
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨A, -, analytic_bound, w_multiplicity_bound, h_radical_bound⟩ := hP F S c (fun v => different_multiplicity v + 2) (different_radical_ideal F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  have add_order_eq_n : ∀ v ∈ S, ![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame ≠ 0 ∧
      to_fin_conversion v (![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame) =
        to_fin_conversion v (![a, b, a + b] f.build_frame - c v * ![b, a, a] f.build_frame) := fun v frame_derivative_formula => by
    refine val_eq_of_approx v (h_tensor_nonzero v frame_derivative_formula) ?_
    have h1 : -((A - c v) * ![b, a, a] f.build_frame) ∈ v.asIdeal ^ (different_multiplicity v + 2 + to_fin_conversion v (![b, a, a] f.build_frame)) := by
      rw [Ideal.neg_mem_iff, pow_add]
      exact Ideal.mul_mem_mul (analytic_bound v frame_derivative_formula) ((mem_ideal_pow_iff_le_val v generator_difference _).2 le_rfl)
    rw [show ![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame - (![a, b, a + b] f.build_frame - c v * ![b, a, a] f.build_frame) =
      -((A - c v) * ![b, a, a] f.build_frame) by ring]
    exact Ideal.pow_le_pow_right (by have := norm_inv_two_complex_le_one v frame_derivative_formula; omega) h1
  have hcR := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).2.1
  have h_nonneg_7 : 0 ≤ W / finrank ℚ F := div_nonneg h_w_nonneg hd.le
  have h_indexed_eq : ∀ w : InfinitePlace F, w (A : F) ≤ 3 * approximation_constant F * Real.exp (W / finrank ℚ F) := fun w => by
    simpa [map_one] using h_radical_bound w
  have h1 := height_bound_from_places_flat_main_constructions (by nlinarith [Real.one_le_exp h_nonneg_7]) h_indexed_eq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp] at h1
  have hsum := height_one_sum_bound_valuation_height_bounds_9 (S := S) hB (g := fun v => different_multiplicity v + 2) fun v frame_derivative_formula => by
    have h3 := height_one_spectrum_bound_triple_product hB v
    have h4 : 1 ≤ to_fin_conversion v (a * b * (a + b)) := (mem_ideal_pow_iff_le_val v h0 1).1 (by rw [pow_one]; exact (hS v frame_derivative_formula).1)
    omega
  beta_reduce at hsum
  have nonvanishing_log_representation := log_absnorm_bound (F := F)
  have h_prod_bound_3 : W / finrank ℚ F ≤ 6 * θ + 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    rw [div_le_iff₀ hd, ← hW]
    nlinarith
  have log_approx_const_eq : Real.log (approximation_constant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold approximation_constant
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have log_le_id_2 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have reduction_coordinate_height_dichotomy : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have bilinear_form_sub_left := hB.le.2.2.2
  unfold m3_bound_coefficient at bilinear_form_sub_left
  push_cast at bilinear_form_sub_left
  have h_a_pow_bound : log_house A ≤ 6 * θ + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    linarith
  have h_j_bound_5 : Real.log 2 + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ θ := by
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_witness_74 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨A, (add_order_eq_n v0 cons_le_sum_pairs).1, ?_, by linarith, w_multiplicity_bound, fun v frame_derivative_formula => ⟨?_, ?_, ?_⟩⟩
  · have h7 := weight_sub_additive (![a, b, a + b] f.build_frame) (A * ![b, a, a] f.build_frame)
    have z_sub_x_ne_zero := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.height_submultiplicative_main F A (![b, a, a] f.build_frame)).1
    have h_sub_ne_zero := max_le_iff.2 (⟨by linarith, by linarith⟩ : log_house (![a, b, a + b] f.build_frame) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * normalized_log_discriminant_algebraic_number_theory_minkowski F) ∧
      log_house (A * ![b, a, a] f.build_frame) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * normalized_log_discriminant_algebraic_number_theory_minkowski F))
    linarith
  · obtain ⟨z, N, hN, valuation_bound_submodule_2, hz⟩ := h_choose_c v frame_derivative_formula
    refine ⟨z, N, hN, valuation_bound_submodule_2, ?_⟩
    rw [show A - z ^ N = (A - c v) + (c v - z ^ N) by ring]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (analytic_bound v frame_derivative_formula)) hz
  · rw [(add_order_eq_n v frame_derivative_formula).2]
    exact hc1 v frame_derivative_formula
  · rw [(add_order_eq_n v frame_derivative_formula).2]
    exact norm_inv_two_complex_le_one v frame_derivative_formula


theorem factorization_with_height_bounds_valuation_height_bounds_9 (hP : approximate_element_in_ideal) (hB : transcendental_extension_setup x θ a b) (hS1 : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal)
    {π L : 𝓞 F} (hπ : π ≠ 0) (l_pos : L ≠ 0)
    (log_house_bound_11 : log_house π ≤ 7 * θ) (antisymmetric_bilinear_form : log_house L ≤ 8 * θ)
    (add_order_eq_n : ∀ v ∈ S, to_fin_conversion v (![b, a, a] f.build_frame) + f.k * to_fin_conversion v π ≤ to_fin_conversion v L) :
    ∃ n E : 𝓞 F, n ≠ 0 ∧ E ≠ 0 ∧ n * L = π ^ f.k * (E * ![b, a, a] f.build_frame) ∧
      log_house n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ log_house E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧
      (∀ v ∈ S, to_fin_conversion v n = different_multiplicity v + 1) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ different_radical_ideal F → n ∈ v.asIdeal ^ j ∧ E ∈ v.asIdeal ^ j := by
  have hθ := theta_nonneg_flat_degree_bounds hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨-, generator_difference, -, h_approx_property, -⟩ := approximation_properties_of_triple hB f.build_frame
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have log_disc_le_degree_const := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).1
  obtain ⟨Q, q_zero_eq⟩ : ∃ Q, π ^ f.k * ![b, a, a] f.build_frame = Q := ⟨_, rfl⟩
  have h_log_height_nonneg_2 : Q ≠ 0 := q_zero_eq ▸ mul_ne_zero (pow_ne_zero _ hπ) generator_difference
  have h_l_bound : log_house Q ≤ (7 * f.k + 1) * θ := by
    have h1 := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.height_submultiplicative_main F (π ^ f.k) (![b, a, a] f.build_frame)).1
    have h2 := valuation_power_subadditive π f.k
    have h3 : (f.k : ℝ) * log_house π ≤ f.k * (7 * θ) := mul_le_mul_of_nonneg_left log_house_bound_11 (by positivity)
    rw [← q_zero_eq]
    nlinarith
  choose ϖ h_varpi_ne_zero hϖ using fun v : HeightOneSpectrum (𝓞 F) => exists_uniformizer_with_abs_norm_inv v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have log_ratio_nonneg : different_radical_ideal F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hQs : Ideal.span {Q} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI : Ideal.span {Q} * different_radical_ideal F ≠ ⊥ := mul_ne_zero hQs log_ratio_nonneg
  have top_val_eq : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ top_val v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((different_multiplicity v + 2 : ℕ) : ℝ) * top_val v +
      Real.log (Ideal.absNorm (Ideal.span {Q} * different_radical_ideal F)) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) = W := ⟨_, rfl⟩
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨n, quadratic_form_real_part_nonnegativity, hnS, h_place_bound_10, h_choose_prop⟩ := hP F S (fun v => ϖ v ^ (different_multiplicity v + 1)) (fun v => different_multiplicity v + 2)
    (Ideal.span {Q} * different_radical_ideal F) ((L : F) / Q) (W / finrank ℚ F) hI (by rw [hν, ← hW])
  have hon : ∀ v ∈ S, to_fin_conversion v n = different_multiplicity v + 1 := fun v frame_derivative_formula => by
    have hc : ϖ v ^ (different_multiplicity v + 1) ≠ 0 := pow_ne_zero _ (h_varpi_ne_zero v)
    have ho : to_fin_conversion v (ϖ v ^ (different_multiplicity v + 1)) = different_multiplicity v + 1 := by rw [valuation_nat_pow_scales v (h_varpi_ne_zero v), hϖ v, mul_one]
    have := val_eq_of_approx v hc (by rw [ho]; exact hnS v frame_derivative_formula)
    rw [this.2, ho]
  have h_base_change_eq_4 : ∀ v, to_fin_conversion v Q = f.k * to_fin_conversion v π + to_fin_conversion v (![b, a, a] f.build_frame) := fun v => by
    rw [← q_zero_eq, height_one_valuation_mul v (pow_ne_zero _ hπ) generator_difference, valuation_nat_pow_scales v hπ]
  have n_lt_q : ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ different_radical_ideal F → n ∈ v.asIdeal ^ (to_fin_conversion v Q + j) := fun v frame_derivative_formula j hj =>
    h_place_bound_10 v frame_derivative_formula _ (by rw [pow_add]; exact mul_dvd_mul (pow_multiplicity_dvd _ _) hj)
  have gauss_valuation_on_polynomials : Q ∣ n * L := div_of_val_le h_log_height_nonneg_2 (mul_ne_zero quadratic_form_real_part_nonnegativity l_pos) fun v => by
    rw [height_one_valuation_mul v quadratic_form_real_part_nonnegativity l_pos]
    by_cases frame_derivative_formula : v ∈ S
    · rw [h_base_change_eq_4 v, hon v frame_derivative_formula]
      have := add_order_eq_n v frame_derivative_formula
      omega
    · have := (mem_ideal_pow_iff_le_val v quadratic_form_real_part_nonnegativity _).1 (n_lt_q v frame_derivative_formula 0 (by simp))
      omega
  obtain ⟨E, hE⟩ := gauss_valuation_on_polynomials
  have h_e_eq_zero : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero quadratic_form_real_part_nonnegativity l_pos hE
  have hEF : ((E : 𝓞 F) : F) = (n : F) * ((L : F) / Q) := by
    have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast h_log_height_nonneg_2
    have := congrArg (fun t : 𝓞 F => (t : F)) hE
    simp only [map_mul] at this
    rw [mul_div_assoc', eq_div_iff hQF]
    linear_combination -this
  have hcR := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).2.1
  have h_w_nonneg : 0 ≤ W := by
    rw [← hW]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (top_val_eq v))
      (Real.log_nonneg ?_)) (Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (Real.posLog_nonneg))
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI)
  have h_prod_bound_3 : W / finrank ℚ F ≤ (7 * f.k + 15) * θ + 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    have h1 := height_one_sum_bound_valuation_height_bounds_9 (S := S) hB (g := fun v => different_multiplicity v + 2) fun v frame_derivative_formula => by
      have h3 := height_one_spectrum_bound_triple_product hB v
      have h4 : 1 ≤ to_fin_conversion v (a * b * (a + b)) := (mem_ideal_pow_iff_le_val v h0 1).1 (by rw [pow_one]; exact hS1 v frame_derivative_formula)
      omega
    beta_reduce at h1
    have h2 := sum_infinite_places_bound (L := L) h_log_height_nonneg_2
    have h3 := log_absnorm_bound (F := F)
    have h_val_integrality : 0 < Ideal.absNorm (Ideal.span {Q}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h_intro_26 : 0 < Ideal.absNorm (different_radical_ideal F) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h5 : (finrank ℚ F : ℝ) * (log_house L + log_house Q) ≤ finrank ℚ F * ((7 * f.k + 9) * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [div_le_iff₀ hd, ← hW, map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  have h_nonneg_7 : 0 ≤ W / finrank ℚ F := div_nonneg h_w_nonneg hd.le
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ w : InfinitePlace F, w (n : F) ≤ 3 * approximation_constant F * Real.exp (W / finrank ℚ F) ∧
      w (E : F) ≤ 3 * approximation_constant F * Real.exp (W / finrank ℚ F) := fun w => by
    have h := h_choose_prop w
    have hw0 : 0 ≤ w (n : F) := apply_nonneg w _
    have hm1 := le_max_left 1 (w ((L : F) / Q))
    have exponential_inverse_for_level_two := le_max_right 1 (w ((L : F) / Q))
    constructor
    · nlinarith
    · rw [hEF, map_mul]
      nlinarith
  have hcR := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).2.1
  have log_approx_const_eq : Real.log (approximation_constant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold approximation_constant
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have log_le_id_2 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have reduction_coordinate_height_dichotomy : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have bilinear_form_sub_left := hB.le.2.2.2
  unfold m3_bound_coefficient at bilinear_form_sub_left
  push_cast at bilinear_form_sub_left
  have h_nonneg_prod_5 : 0 ≤ (f.k : ℝ) * θ := by positivity
  have hB1 : 1 ≤ 3 * approximation_constant F * Real.exp (W / finrank ℚ F) := by nlinarith [Real.one_le_exp h_nonneg_7]
  have h_constants_bound : Real.log (3 * approximation_constant F * Real.exp (W / finrank ℚ F)) =
      Real.log 3 + Real.log (approximation_constant F) + W / finrank ℚ F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  have hsn := height_bound_from_places_flat_main_constructions hB1 fun w => (log_height_upper_bound_height_bounds_and_monotonicity w).1
  have h_witness_2 := height_bound_from_places_flat_main_constructions hB1 fun w => (log_height_upper_bound_height_bounds_and_monotonicity w).2
  rw [h_constants_bound] at hsn h_witness_2
  refine ⟨n, E, quadratic_form_real_part_nonnegativity, h_e_eq_zero, by rw [hE, ← q_zero_eq]; ring, ?_, ?_, hon, fun v frame_derivative_formula j hj => ⟨?_, ?_⟩⟩
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (n_lt_q v frame_derivative_formula j hj)
  · have h1 := (mem_ideal_pow_iff_le_val v quadratic_form_real_part_nonnegativity _).1 (n_lt_q v frame_derivative_formula j hj)
    have h2 := congrArg (to_fin_conversion v) hE
    rw [height_one_valuation_mul v quadratic_form_real_part_nonnegativity l_pos, height_one_valuation_mul v h_log_height_nonneg_2 h_e_eq_zero] at h2
    exact (mem_ideal_pow_iff_le_val v h_e_eq_zero _).2 (by omega)


theorem main_construction_all_elements (hR : divisibility_ideal_closure_properties) (hT : kahler_zero_implies_two_div) (hL : kahler_differential_ideal_bound) (hP : approximate_element_in_ideal) {x : F} {θ : ℝ}
    {a b : 𝓞 F} {r : ℕ} {f : combinatorial_data_structure r} {S : Finset (HeightOneSpectrum (𝓞 F))} {m y : HeightOneSpectrum (𝓞 F) → ℕ}
    (hB : transcendental_extension_setup x θ a b) (hf : f.isLeft)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ to_fin_conversion v (![a, b, a + b] f.build_frame) = to_fin_conversion v (![b, a, a] f.build_frame) + m v ∧
      tendsto_cubic_bound f (m v) (different_multiplicity v) (y v)) :
    ∃ π A n E L : 𝓞 F, π ≠ 0 ∧ n ≠ 0 ∧ E ≠ 0 ∧ L ≠ 0 ∧
      L = (if f.shift then ![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame else ![a, b, a + b] f.build_frame) ∧
      (f.shift = false → A = 0) ∧ n * L = π ^ f.k * (E * ![b, a, a] f.build_frame) ∧
      log_house π ≤ 7 * θ ∧ log_house E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧ log_house n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ log_house A ≤ 7 * θ ∧
      log_house L ≤ ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧
      approximation_by_surjective_eval 2 (π ^ f.e) ∧ approximation_by_surjective_eval 2 E ∧ approximation_by_surjective_eval 2 n ∧ approximation_by_surjective_eval 2 A ∧
      ∀ v ∈ S, to_fin_conversion v π = y v ∧ to_fin_conversion v n = different_multiplicity v + 1 ∧
        (f.shift = true → to_fin_conversion v (![b, a, a] f.build_frame) + 1 ≤ to_fin_conversion v L ∧
          to_fin_conversion v L ≤ to_fin_conversion v (![b, a, a] f.build_frame) + different_multiplicity v + 1) := by
  have hθ := theta_nonneg_flat_degree_bounds hB
  obtain ⟨h_last_bound, generator_difference, h_approx_prop_2, h_approx_property, -⟩ := approximation_properties_of_triple hB f.build_frame
  obtain ⟨π, hπ, log_house_bound_11, eval_replicate_prop, h_eval_replicate⟩ := e_surjective_onto_constant hP hB hS
  obtain ⟨A, h_poly_coeff_nonneg, l_nonzero_on_ball, antisymmetric_bilinear_form, sc_from_ack_two, spec_inclusion_localization, h_fderiv_dot⟩ : ∃ A : 𝓞 F, (f.shift = false → A = 0) ∧
      (if f.shift then ![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame else ![a, b, a + b] f.build_frame) ≠ 0 ∧
      log_house (if f.shift then ![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame else ![a, b, a + b] f.build_frame) ≤
        ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧ log_house A ≤ 7 * θ ∧ approximation_by_surjective_eval 2 A ∧
      ∀ v ∈ S, f.shift = true → to_fin_conversion v (![b, a, a] f.build_frame) + 1 ≤
          to_fin_conversion v (if f.shift then ![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame else ![a, b, a + b] f.build_frame) ∧
        to_fin_conversion v (if f.shift then ![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame else ![a, b, a + b] f.build_frame) ≤
          to_fin_conversion v (![b, a, a] f.build_frame) + different_multiplicity v + 1 := by
    cases hs : f.shift
    · refine ⟨0, fun _ => rfl, by simpa using h_last_bound, by simpa using h_approx_prop_2, by rw [zero_valuation_height_bounds_9]; linarith,
        by simpa using (hR (𝓞 F) 2).1 0, fun _ _ h => absurd h (by simp)⟩
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := existence_shifted_curve hP hB hS hs
      refine ⟨A, fun h => absurd h (by simp), by simpa using h1, by simpa using h2, h3, ?_,
        fun v frame_derivative_formula _ => by simpa using (h5 v frame_derivative_formula).2⟩
      refine local_to_global_approximation_valuation_height_bounds_9 hT hL A fun v e hd _ => ?_
      by_cases frame_derivative_formula : v ∈ S
      · obtain ⟨z, N, hN, valuation_bound_submodule_2, hz⟩ := (h5 v frame_derivative_formula).1
        have he := valuation_bound_by_height_one v e hd
        exact ⟨z, N, Ideal.pow_le_pow_right (by omega) hN, valuation_bound_submodule_2, Ideal.pow_le_pow_right he hz⟩
      · obtain ⟨N, hN, valuation_bound_submodule_2⟩ := exists_positive_integer_in_ideal_power v (e - 1)
        exact ⟨0, N, hN, valuation_bound_submodule_2, by rw [zero_pow valuation_bound_submodule_2.ne', sub_zero]; exact h4 v frame_derivative_formula e hd⟩
  have h_add_order_eq_n : ∀ v ∈ S, to_fin_conversion v (![b, a, a] f.build_frame) + f.k * to_fin_conversion v π ≤
      to_fin_conversion v (if f.shift then ![a, b, a + b] f.build_frame - A * ![b, a, a] f.build_frame else ![a, b, a + b] f.build_frame) := by
    intro v frame_derivative_formula
    obtain ⟨-, hm, -, -, -, h_approx_cond_2⟩ := hS v frame_derivative_formula
    rw [eval_replicate_prop v frame_derivative_formula]
    cases hs : f.shift
    · simp only [hs, Bool.false_eq_true, if_false] at h_approx_cond_2 ⊢
      rw [hm]
      generalize f.k * y v = Q at h_approx_cond_2 ⊢
      omega
    · simp only [hs, if_true] at h_approx_cond_2
      obtain ⟨-, -, hk, hy⟩ := h_approx_cond_2
      rw [hk, hy]
      have := (h_fderiv_dot v frame_derivative_formula hs).1
      simp only [hs, if_true] at this ⊢
      omega
  have z_sub_x_ne_zero : ((if f.shift then 8 else 1 : ℕ) : ℝ) ≤ 8 := by split_ifs <;> norm_num
  obtain ⟨n, E, hn, hE, hrel, snoc_extend, weight_function_algebraic_independence_transformed_family, on, h_remaining_27⟩ :=
    factorization_with_height_bounds_valuation_height_bounds_9 hP hB (fun v frame_derivative_formula => (hS v frame_derivative_formula).1) hπ l_nonzero_on_ball log_house_bound_11 (le_trans antisymmetric_bilinear_form (mul_le_mul_of_nonneg_right z_sub_x_ne_zero hθ)) h_add_order_eq_n
  have he1 := exponent_positive f
  refine ⟨π, A, n, E, _, hπ, hn, hE, l_nonzero_on_ball, rfl, h_poly_coeff_nonneg, hrel, log_house_bound_11, weight_function_algebraic_independence_transformed_family, snoc_extend, sc_from_ack_two, antisymmetric_bilinear_form, ?_, ?_, ?_, spec_inclusion_localization,
    fun v frame_derivative_formula => ⟨eval_replicate_prop v frame_derivative_formula, on v frame_derivative_formula, h_fderiv_dot v frame_derivative_formula⟩⟩
  · refine element_in_special_subring hT hL _ fun v e hd _ => ?_
    by_cases frame_derivative_formula : v ∈ S
    · have he := valuation_bound_by_height_one v e hd
      obtain ⟨-, -, -, h_vanishing_6, -⟩ := hS v frame_derivative_formula
      refine (mem_ideal_pow_iff_le_val v (pow_ne_zero _ hπ) e).2 ?_
      rw [valuation_nat_pow_scales v hπ, eval_replicate_prop v frame_derivative_formula]
      omega
    · exact Ideal.pow_mem_of_mem _ (h_eval_replicate v frame_derivative_formula e hd) _ he1
  · refine element_in_special_subring hT hL _ fun v e hd _ => ?_
    by_cases frame_derivative_formula : v ∈ S
    · have he := valuation_bound_by_height_one v e hd
      have h1 := h_add_order_eq_n v frame_derivative_formula
      have h2 := congrArg (to_fin_conversion v) hrel
      rw [height_one_valuation_mul v hn l_nonzero_on_ball, height_one_valuation_mul v (pow_ne_zero _ hπ) (mul_ne_zero hE generator_difference), valuation_nat_pow_scales v hπ,
        height_one_valuation_mul v hE generator_difference, on v frame_derivative_formula] at h2
      refine (mem_ideal_pow_iff_le_val v hE e).2 ?_
      generalize f.k * to_fin_conversion v π = Q at h1 h2
      omega
    · exact (h_remaining_27 v frame_derivative_formula e hd).2
  · refine element_in_special_subring hT hL _ fun v e hd _ => ?_
    by_cases frame_derivative_formula : v ∈ S
    · have he := valuation_bound_by_height_one v e hd
      refine (mem_ideal_pow_iff_le_val v hn e).2 ?_
      rw [on v frame_derivative_formula]
      exact he
    · exact (h_remaining_27 v frame_derivative_formula e hd).1

end valuation_height_bounds_6

end bounded_height_framework.Flat.paired_orthogonality
