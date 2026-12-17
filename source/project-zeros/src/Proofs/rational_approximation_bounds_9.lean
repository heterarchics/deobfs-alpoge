module
public import Proofs.component_vector_construction
public import Proofs.rational_approximation_sum_3
public import Proofs.rational_approximation_bounds_8
public import Proofs.coboundary_entropy

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2

namespace gauss_sum_relation_bounds

theorem log_one_plus_exp_le_linear_bound {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + Real.exp t) ≤ t + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith

theorem log_le_kZ {y Z : ℝ} {k : ℕ} (hy : 0 < y) (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) (h : y ≤ Z ^ k) :
    Real.log y ≤ k * Z := by
  calc Real.log y ≤ Real.log (Z ^ k) := Real.log_le_log hy h
    _ = k * Real.log Z := Real.log_pow Z k
    _ ≤ k * Z := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Z)
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

theorem absolute_value_bound_gamma {Z ρ supported_by_K_only : ℝ} {k : ℕ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (rho_negative : ρ ≤ Z) (spec_map_comp_eq : 0 ≤ supported_by_K_only) (h_support_le_z : supported_by_K_only ≤ Z) :
    Z / ((24 * (supported_by_K_only + 1) * Z ^ k)⁻¹ / ρ) ≤ Z ^ (k + 4) := by
  rw [div_div_eq_mul_div, div_inv_eq_mul]
  have h_z_nonneg : 0 ≤ Z := by linarith
  have a1 : Z * ρ ≤ Z * Z := mul_le_mul_of_nonneg_left rho_negative h_z_nonneg
  have a2 : Z * ρ * (24 * (supported_by_K_only + 1)) ≤ Z * Z * (24 * (Z + 1)) :=
    mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have a3 : Z * Z * (24 * (Z + 1)) ≤ Z ^ 4 := by
    have : (0 : ℝ) ≤ Z * Z - 24 * Z - 24 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg h_z_nonneg h_z_nonneg) this]
  have hZc : 0 ≤ Z ^ k := by positivity
  calc Z * ρ * (24 * (supported_by_K_only + 1) * Z ^ k) = Z * ρ * (24 * (supported_by_K_only + 1)) * Z ^ k := by ring
    _ ≤ Z ^ 4 * Z ^ k := mul_le_mul_of_nonneg_right (a2.trans a3) hZc
    _ = Z ^ (k + 4) := by ring

theorem n_le_two_en {Z ρ L₁ : ℝ} {k : ℕ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hk : 21 * ((k : ℝ) + 9) ≤ Z) (h_delta_bound_3 : 0 ≤ ρ)
    (rho_negative : ρ ≤ Z) (hL₁ : L₁ ≤ ((k : ℝ) + 4) * Z) (l1_pos : 0 ≤ L₁) :
    ρ * (20 * Z * (1 + L₁)) + 1 + 1 ≤ Z ^ 4 := by
  have h_z_nonneg : 0 ≤ Z := by linarith
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a1 : 1 + L₁ ≤ ((k : ℝ) + 5) * Z := by nlinarith
  have a2 : 20 * Z * (1 + L₁) ≤ 20 * Z * (((k : ℝ) + 5) * Z) := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : ρ * (20 * Z * (1 + L₁)) ≤ Z * (20 * Z * (((k : ℝ) + 5) * Z)) :=
    mul_le_mul rho_negative a2 (by positivity) h_z_nonneg
  have h_last_result : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith)
  have choice_2_aI1_n1_le_k0_2T : Z * (20 * Z * (((k : ℝ) + 5) * Z)) = 20 * ((k : ℝ) + 5) * Z ^ 3 := by ring
  have choice_a_n1_bound : 21 * ((k : ℝ) + 5) * Z ^ 3 ≤ Z * Z ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have card_le_two_pow_T : (2 : ℝ) ≤ ((k : ℝ) + 5) * Z ^ 3 := by nlinarith
  have choice_complex_product_le : Z ^ 4 = Z * Z ^ 3 := by ring
  linarith

theorem log_min_delta_epsilon_bound {N Z x supported_by_K_only δ e : ℝ} {k j : ℕ} (valuation_bound_submodule_2 : 0 < N) (hN : N ≤ Z ^ 4) (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z)
    (hx1 : 1 ≤ x) (h_is_integral_14 : x ≤ Z) (spec_map_comp_eq : 0 ≤ supported_by_K_only) (h_support_le_z : supported_by_K_only ≤ Z) (he : e = (24 * (supported_by_K_only + 1) * Z ^ k)⁻¹)
    (h_inv_bound_4 : (x * (1 + Real.exp (Z ^ j)))⁻¹ ≤ δ) (hδ1 : δ ≤ 1) :
    Real.log (2 * N / min δ e) ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by
  have h_z_nonneg : 0 ≤ Z := by linarith
  have jac_det_field : 1 ≤ Z := by linarith
  have hE : 0 ≤ Z ^ j := by positivity
  have hW : 0 < 24 * (supported_by_K_only + 1) * Z ^ k := by positivity
  have h_exp_pos : 0 < e := by rw [he]; positivity
  have e_exists : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have : 1 ≤ Z ^ k := one_le_pow₀ jac_det_field
    nlinarith
  have h_delta_2 : 0 < δ := lt_of_lt_of_le (by positivity) h_inv_bound_4
  have h_exp_eq : δ * e ≤ min δ e :=
    le_min (mul_le_of_le_one_right h_delta_2.le e_exists) (mul_le_of_le_one_left h_exp_pos.le hδ1)
  have h_delta_inv : δ⁻¹ ≤ x * (1 + Real.exp (Z ^ j)) := inv_le_of_inv_le₀ (by positivity) h_inv_bound_4
  have c1 : 2 * N / min δ e ≤ 2 * N / (δ * e) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos h_delta_2 h_exp_pos) h_exp_eq
  have c2 : 2 * N / (δ * e) = 2 * N * (24 * (supported_by_K_only + 1) * Z ^ k) * δ⁻¹ := by
    rw [he]
    field_simp
  have matrix_divisibility_implies_subspace_preservation : 2 * N * (24 * (supported_by_K_only + 1) * Z ^ k) ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) := by
    have : 0 ≤ Z ^ k := by positivity
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have four_element_fin_vector : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ Z ^ (k + 7) := by
    have d1 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z :=
      mul_le_mul_of_nonneg_left h_is_integral_14 (by positivity)
    have d2 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z = 48 * (Z + 1) * (Z ^ 5 * Z ^ k) := by ring
    have d3 : Z ^ (k + 7) = Z ^ 2 * (Z ^ 5 * Z ^ k) := by ring
    have linear_combination_bounded_by_exponential : 48 * (Z + 1) ≤ Z ^ 2 := by nlinarith
    have complex_sum_bounded_by : 0 ≤ Z ^ 5 * Z ^ k := by positivity
    have derivation_six_is_zero := mul_le_mul_of_nonneg_right linear_combination_bounded_by_exponential complex_sum_bounded_by
    rw [d2] at d1
    rw [d3]
    linarith
  have linear_bound_coefficient : 2 * N / min δ e ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := by
    refine c1.trans (c2.le.trans ?_)
    have p1 : 0 ≤ 2 * N * (24 * (supported_by_K_only + 1) * Z ^ k) := by positivity
    calc 2 * N * (24 * (supported_by_K_only + 1) * Z ^ k) * δ⁻¹
        ≤ 2 * N * (24 * (supported_by_K_only + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) := mul_le_mul_of_nonneg_left h_delta_inv p1
      _ ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) :=
          mul_le_mul_of_nonneg_right matrix_divisibility_implies_subspace_preservation (by positivity)
      _ = 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x * (1 + Real.exp (Z ^ j)) := by ring
      _ ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := mul_le_mul_of_nonneg_right four_element_fin_vector (by positivity)
  have hpos : 0 < 2 * N / min δ e := div_pos (by linarith) (lt_min h_delta_2 h_exp_pos)
  calc Real.log (2 * N / min δ e) ≤ Real.log (Z ^ (k + 7) * (1 + Real.exp (Z ^ j))) := Real.log_le_log hpos linear_bound_coefficient
    _ = Real.log (Z ^ (k + 7)) + Real.log (1 + Real.exp (Z ^ j)) := Real.log_mul (by positivity) (by positivity)
    _ ≤ ((k + 7 : ℕ) : ℝ) * Z + (Z ^ j + 1) := by
        have f1 := log_le_kZ (k := k + 7) (by positivity) jac_det_field le_rfl
        have f2 := log_one_plus_exp_le_linear_bound hE
        linarith
    _ = ((k : ℝ) + 7) * Z + Z ^ j + 1 := by push_cast; ring

theorem log_product_le_pow {Z x supported_by_K_only ρ N ℓ h : ℝ} {k j : ℕ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hx1 : 1 ≤ x) (h_is_integral_14 : x ≤ Z) (spec_map_comp_eq : 0 ≤ supported_by_K_only)
    (h_support_le_z : supported_by_K_only ≤ Z) (h_delta_bound_3 : 0 ≤ ρ) (rho_negative : ρ ≤ Z) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ Z ^ 4)
    (hℓ : ℓ ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1) (hk : 21 * ((k : ℝ) + 9) ≤ Z)
    (hh : Z ^ (10 * (k + j) + 100) ≤ h) :
    ρ * (supported_by_K_only * (Z + 1)) + 0 + 2 * supported_by_K_only * N * ℓ ≤ h / x := by
  have h_z_nonneg : 0 ≤ Z := by linarith
  have jac_det_field : 1 ≤ Z := by linarith
  have hxpos : 0 < x := by linarith
  rw [le_div_iff₀ hxpos]
  have hP1 : 1 ≤ Z ^ j := one_le_pow₀ jac_det_field
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have g1 : ρ * (supported_by_K_only * (Z + 1)) ≤ Z * (Z * (2 * Z)) :=
    mul_le_mul rho_negative (mul_le_mul h_support_le_z (by linarith) (by linarith) h_z_nonneg) (by positivity) h_z_nonneg
  have g2 : 2 * supported_by_K_only * N ≤ 2 * Z * Z ^ 4 := by
    have := mul_le_mul h_support_le_z hN valuation_bound_submodule_2 h_z_nonneg
    linarith
  have hU : 0 ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by positivity
  have eta2_over_eta3_cubed : 2 * supported_by_K_only * N * ℓ ≤ 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) :=
    (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans (mul_le_mul_of_nonneg_right g2 hU)
  have hW : 1 ≤ Z * Z ^ j := one_le_mul_of_one_le_of_one_le jac_det_field hP1
  have analytic_zeta_polynomial_dependence_result : ((k : ℝ) + 7) * Z + Z ^ j + 1 ≤ ((k : ℝ) + 9) * (Z * Z ^ j) := by
    have u1 : Z ≤ Z * Z ^ j := le_mul_of_one_le_right h_z_nonneg hP1
    have primrec_snd_unpair : Z ^ j ≤ Z * Z ^ j := le_mul_of_one_le_left (by positivity) jac_det_field
    have witt_vector_generator_root_height_bounds_3_2 : ((k : ℝ) + 7) * Z ≤ ((k : ℝ) + 7) * (Z * Z ^ j) := mul_le_mul_of_nonneg_left u1 (by positivity)
    nlinarith
  have integer_null_vector_existence_result : Z * (Z * (2 * Z)) ≤ 2 * Z ^ 5 * (Z * Z ^ j) := by
    have v1 : Z * (Z * (2 * Z)) = 2 * Z ^ 3 := by ring
    have v2 : Z ^ 3 ≤ Z ^ 5 := pow_le_pow_right₀ jac_det_field (by norm_num)
    have v3 : Z ^ 5 ≤ Z ^ 5 * (Z * Z ^ j) := le_mul_of_one_le_right (by positivity) hW
    rw [v1]
    linarith
  have auxiliary_lie_divisor_coefficient_bound : 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) ≤ 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) := by
    have period_matrix_col0 : 2 * Z * Z ^ 4 = 2 * Z ^ 5 := by ring
    rw [period_matrix_col0]
    exact mul_le_mul_of_nonneg_left analytic_zeta_polynomial_dependence_result (by positivity)
  have main_hypotheses_implication_lie_lattice_entry_bounds : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) ≤ Z ^ 7 * Z ^ j := by
    have h_weight : Z ^ 7 * Z ^ j = Z * (Z ^ 5 * (Z * Z ^ j)) := by ring
    have opaque_ten_hypothesis_implication_chain : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) =
        (2 * ((k : ℝ) + 10)) * (Z ^ 5 * (Z * Z ^ j)) := by ring
    rw [h_weight, opaque_ten_hypothesis_implication_chain]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have secondary_hypotheses_implication : Z ^ 7 * Z ^ j * x ≤ h := by
    have ceiling_quotient_formula : Z ^ 7 * Z ^ j * x ≤ Z ^ 7 * Z ^ j * Z := mul_le_mul_of_nonneg_left h_is_integral_14 (by positivity)
    have degree_formula_local_embedding_approximation : Z ^ 7 * Z ^ j * Z = Z ^ (j + 8) := by ring
    have unit_shift_lemma : Z ^ (j + 8) ≤ Z ^ (10 * (k + j) + 100) := pow_le_pow_right₀ jac_det_field (by omega)
    linarith
  have hsum : ρ * (supported_by_K_only * (Z + 1)) + 0 + 2 * supported_by_K_only * N * ℓ ≤ Z ^ 7 * Z ^ j := by linarith
  exact (mul_le_mul_of_nonneg_right hsum hxpos.le).trans secondary_hypotheses_implication

theorem limit_is_lipschitz {supported_by_K_only T e δ' : ℝ} (spec_map_comp_eq : 0 ≤ supported_by_K_only) (hT : 0 < T) (he : e = (24 * (supported_by_K_only + 1) * T)⁻¹) (h_delta_le_e : δ' ≤ e) :
    4 * (supported_by_K_only + 1) * (e + 0 + 5 * δ') ≤ T⁻¹ := by
  have h1 : 24 * (supported_by_K_only + 1) * e = T⁻¹ := by
    rw [he]
    field_simp
  have h2 : 0 ≤ 4 * (supported_by_K_only + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (by linarith : e + 0 + 5 * δ' ≤ 6 * e) h2
  linarith

end gauss_sum_relation_bounds

theorem main_rat_approximation_existence :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ), uniform_random_variable V → Real.log (Fintype.card Γ) ≤ R.Z →
    ∀ ρ : ℝ≥0, 1 ≤ ρ → (ρ : ℝ) ≤ R.Z → ∀ δ : ℝ, (tendsto_to_zero_transverse_tendsto.x * (1 + Real.exp (R.Z ^ cubic_degree_bound_bounded_height_framework)))⁻¹ ≤ δ → δ ≤ 1 →
    ∃ y : tendsto_to_zero_transverse_tendsto.w.W.M.F, tendsto_to_zero_transverse_tendsto.w.IsRat y (R.Z ^ 20) (tendsto_to_zero_transverse_tendsto.h / tendsto_to_zero_transverse_tendsto.x) ∧ norm_from_origin (proj_onto_set y) ≤ δ ∧
      dist y (ρ • kernel_quotient_path_construction tendsto_to_zero_transverse_tendsto.w.W V) ≤ (R.sc'.T)⁻¹ := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ⟨max 1 (21 * ((scalar_multiple_of_set_sequence : ℝ) + 9)), ?_⟩⟩
  intro tendsto_to_zero_transverse_tendsto R hx Γ _ V hV hVc ρ rho_cont_diff rho_negative δ h_inv_bound_4 hδ1
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  have hxc : 21 * ((scalar_multiple_of_set_sequence : ℝ) + 9) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have z_lower_bound_2 : 100 ≤ R.Z := R.lower_bound_z
  have jac_det_field : 1 ≤ R.Z := by linarith
  have h_is_integral_14 : tendsto_to_zero_transverse_tendsto.x ≤ R.Z := by
    have h1 := R.z_upper_bound
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.q0_prime.one_lt.le)
    have hxa : tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
      calc tendsto_to_zero_transverse_tendsto.x = tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.a_nonneg])
    have hpos : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hq hpos
    linarith
  have h_case : 21 * ((scalar_multiple_of_set_sequence : ℝ) + 9) ≤ R.Z := hxc.trans h_is_integral_14
  have h_support_ge_100 : 100 ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only := tendsto_to_zero_transverse_tendsto.w.entropy_admissible.hundred
  have spec_map_comp_eq : 0 ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only := by linarith
  have h_support_le_z : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ R.Z := by
    have : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    exact this.trans R.bound_le_S
  have hT : R.sc'.T = R.Z ^ scalar_multiple_of_set_sequence := R.t_eq_z_pow
  have h_t_pos_2 : 0 < R.sc'.T := by rw [hT]; positivity
  have h_scaled_var_ge_one : (1 : ℝ) ≤ ρ := by exact_mod_cast rho_cont_diff
  have rho_pos : (0 : ℝ) < ρ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (24 * (tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1) * R.sc'.T)⁻¹ := ⟨_, rfl⟩
  have e_z_nonneg : e = (24 * (tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1) * R.Z ^ scalar_multiple_of_set_sequence)⁻¹ := by rw [he, hT]
  have h_exp_pos : 0 < e := by rw [he]; positivity
  have e_exists : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have h_sq_le_pow4 : 1 ≤ 24 * (tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1) := by linarith
    have analytic_approx : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ jac_det_field
    exact one_le_mul_of_one_le_of_one_le h_sq_le_pow4 analytic_approx
  obtain ⟨δ₁, hδ₁⟩ : ∃ d : ℝ, d = e / ρ := ⟨_, rfl⟩
  have h_delta_pos_2 : 0 < δ₁ := by rw [hδ₁]; exact div_pos h_exp_pos rho_pos
  have h_delta_le_one : δ₁ ≤ 1 := by
    rw [hδ₁]
    exact (div_le_self h_exp_pos.le h_scaled_var_ge_one).trans e_exists
  have hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H V ≤ R.Z ^ 2 := by
    rw [additive_combinatorics_sieve.entropy_eq_log_card_uniform hV]
    have : R.Z ≤ R.Z ^ 2 := by
      calc R.Z = R.Z ^ 1 := (pow_one _).symm
        _ ≤ R.Z ^ 2 := pow_le_pow_right₀ jac_det_field (by norm_num)
    linarith
  obtain ⟨y₁, hy₁, hd₁, -⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.rational_approximation_of_family tendsto_to_zero_transverse_tendsto.w hV.1 jac_det_field h_delta_pos_2 h_delta_le_one hH
  have h_embedding_3 : R.Z / δ₁ ≤ R.Z ^ (scalar_multiple_of_set_sequence + 4) := by
    rw [hδ₁, e_z_nonneg]
    exact gauss_sum_relation_bounds.absolute_value_bound_gamma z_lower_bound_2 rho_negative spec_map_comp_eq h_support_le_z
  have hL₁ : Real.log (R.Z / δ₁) ≤ ((scalar_multiple_of_set_sequence : ℝ) + 4) * R.Z := by
    have := gauss_sum_relation_bounds.log_le_kZ (div_pos (by linarith) h_delta_pos_2) jac_det_field h_embedding_3
    push_cast at this
    linarith
  have l1_pos : 0 ≤ Real.log (R.Z / δ₁) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_delta_pos_2]
    linarith
  generalize Real.log (R.Z / δ₁) = L₁ at hy₁ hL₁ l1_pos
  have hy₂ := hy₁.smul ρ
  have hd₂ : dist (ρ • y₁) (ρ • kernel_quotient_path_construction tendsto_to_zero_transverse_tendsto.w.W V) ≤ e := by
    rw [normed_smul_metric_space.dist_smul_nnreal]
    calc (ρ : ℝ) * dist y₁ (kernel_quotient_path_construction tendsto_to_zero_transverse_tendsto.w.W V) ≤ ρ * δ₁ := mul_le_mul_of_nonneg_left hd₁ ρ.2
      _ = e := by rw [hδ₁]; field_simp
  have hR1 : 1 ≤ (ρ : ℝ) * (20 * R.Z * (1 + L₁)) := by
    have h_pow_le_pow_48 : 20 * R.Z ≤ 20 * R.Z * (1 + L₁) := le_mul_of_one_le_right (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le h_scaled_var_ge_one (by linarith)
  have h_delta_2 : 0 < δ := lt_of_lt_of_le (by positivity) h_inv_bound_4
  have delta_prime_pos : 0 < min δ e := lt_min h_delta_2 h_exp_pos
  have h_delta_bound_8 : min δ e ≤ 1 / 4 := by
    have : e ≤ 1 / 4 := by
      rw [he]
      have analytic_approx : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ jac_det_field
      have h4 : 4 ≤ 24 * (tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1) * R.sc'.T := by
        have : 4 ≤ 24 * (tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1) := by linarith
        calc (4 : ℝ) ≤ 24 * (tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1) := this
          _ ≤ 24 * (tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1) * R.sc'.T := le_mul_of_one_le_right (by linarith) analytic_approx
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    exact (min_le_right _ _).trans this
  have hN : is_nonpositive_on_special_set ((ρ • kernel_quotient_path_construction tendsto_to_zero_transverse_tendsto.w.W V) ⊞₂ (0 : tendsto_to_zero_transverse_tendsto.w.W.M.F)) := by
    rw [normed_smul_metric_space.op_zero_right]
    exact (loc_implies_of_construction hV.1).smul ρ
  have hz : tendsto_to_zero_transverse_tendsto.w.IsRat (0 : tendsto_to_zero_transverse_tendsto.w.W.M.F) 1 0 := (Ext.IsRat.zero_2 : tendsto_to_zero_transverse_tendsto.w.IsRat 0 0 0).mono zero_le_one le_rfl
  obtain ⟨u, hu, hu0, hud⟩ :=
    rational_approximation_sum_rational_approximation_existence_3 tendsto_to_zero_transverse_tendsto.w hy₂ hz hR1 le_rfl hN hd₂ (dist_self _).le delta_prime_pos h_delta_bound_8
  rw [normed_smul_metric_space.op_zero_right] at hud
  have ideal_power_membership_2 := gauss_sum_relation_bounds.n_le_two_en z_lower_bound_2 h_case rho_pos.le rho_negative hL₁ l1_pos
  have valuation_bound_submodule_2 : 0 < (ρ : ℝ) * (20 * R.Z * (1 + L₁)) + 1 + 1 := by linarith
  have hL₂ := gauss_sum_relation_bounds.log_min_delta_epsilon_bound valuation_bound_submodule_2 ideal_power_membership_2 z_lower_bound_2 hx1 h_is_integral_14 spec_map_comp_eq h_support_le_z e_z_nonneg h_inv_bound_4 hδ1
  refine ⟨u, hu.mono ?_ ?_, hu0.trans (min_le_left _ _), hud.trans ?_⟩
  · have g1 := mul_le_mul h_support_le_z ideal_power_membership_2 valuation_bound_submodule_2.le (by linarith : (0 : ℝ) ≤ R.Z)
    have g2 : R.Z * R.Z ^ 4 ≤ R.Z ^ 20 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ jac_det_field (by norm_num)
    linarith
  · exact gauss_sum_relation_bounds.log_product_le_pow z_lower_bound_2 hx1 h_is_integral_14 spec_map_comp_eq h_support_le_z rho_pos.le rho_negative valuation_bound_submodule_2.le ideal_power_membership_2 hL₂ h_case R.sieve_height_bound
  · exact gauss_sum_relation_bounds.limit_is_lipschitz spec_map_comp_eq h_t_pos_2 he (min_le_right _ _)

end rational_approximation_existence_2

end spectral_character_approximation
