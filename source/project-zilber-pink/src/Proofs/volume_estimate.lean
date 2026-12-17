import Proofs.volume_counting_bound

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

theorem main_volume_estimate (P : valid_params_probabilistic_independence_bounds) {B : Type} [Fintype B] (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (gaussian_pair_density.integrand j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (OpSubgroupStructure B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (height_product_bound_height_invariance_and_dependence : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(shifted_finsupp_construction j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have h_top_val_finite : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_top_val_finite
  have finrank_eq_3 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := gaussian_pair_density.gaussian_integral_approx j hκ hS hfin fun ω hω => gaussian_pair_density.product_gaussian_local_bound j hκ hε hε' hA hAN hN (height_product_bound_height_invariance_and_dependence ω hω)
  rw [finrank_eq_3] at h
  simpa only [hr, mul_assoc] using h

theorem scaling_identity_pair_correlation_complexity {B : Type} [Fintype B] (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (gaussian_pair_density.integrand j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (gaussian_pair_density.integrand j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [gaussian_pair_density.integrand, gaussian_pair_density.gaussian_scaling_gaussian_pair_density _ hσ, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow]
  field_simp
  ring

theorem threshold_lower_and_upper_bounds (b n : ℕ) {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ sigma_bound b n ε ∧ 20 * (n : ℝ) ≤ sigma_bound b n ε ∧
      Real.exp (-(sigma_bound b n ε / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have quadratic_form_real_part_nonnegativity : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := (b + 2) * Real.log (1 / ε) + b * Real.log 3 with hX
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h_witness_50 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h_log_height_nonneg_3 : 0 ≤ X := by positivity
  set M : ℝ := max 5 (Real.sqrt X) with hM
  have hA : sigma_bound b n ε = 4 * n * M := rfl
  have hq : sigma_bound b n ε / (4 * n) = M := by
    rw [hA]; exact mul_div_cancel_left₀ M (by positivity)
  have h_total_coeff_degree : 5 ≤ M := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hq]
    have subalgebra_from_hypotheses_2 : X ≤ M ^ 2 := by
      have h1 : Real.sqrt X ≤ M := le_max_right _ _
      have h2 := Real.sq_sqrt h_log_height_nonneg_3
      nlinarith [Real.sqrt_nonneg X]
    have exp_nilpotent_intertiner : Real.exp (-M ^ 2) ≤ Real.exp (-X) := Real.exp_le_exp.2 (by linarith)
    have complex_sign_to_zmod2 : Real.exp (-X) * 3 ^ b = ε ^ 2 * ε ^ b := by
      have e1 : -X = ((b + 2 : ℕ) : ℝ) * Real.log ε + -((b : ℝ) * Real.log 3) := by
        rw [hX, one_div, Real.log_inv]; push_cast; ring
      rw [e1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hε, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp
      ring
    calc Real.exp (-M ^ 2) * 3 ^ b ≤ Real.exp (-X) * 3 ^ b := by gcongr
      _ = ε ^ 2 * ε ^ b := complex_sign_to_zmod2

theorem gaussian_lower_bound {B : Type} [Fintype B] (j : B → ℕ) (n : ℕ) (A : ℝ) (hjn : ∀ β, j β + 1 ≤ n) :
    (Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n)) ^ Fintype.card B ≤ gaussian_pair_density.integrand j 1 fun _ => (A, 0) := by
  unfold gaussian_pair_density.integrand
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with β hβ
  rw [gaussian_pair_density.gaussian_pdf_formula _ one_pos]
  have hj : (1 : ℝ) ≤ (j β : ℝ) + 1 := by
    have := (Nat.cast_nonneg (j β) : (0 : ℝ) ≤ _); linarith
  have h_j1_le_n : (j β : ℝ) + 1 ≤ n := by exact_mod_cast hjn β
  have e : (A, (0 : ℝ)).1 ^ 2 + (A, (0 : ℝ)).2 ^ 2 = A ^ 2 := by simp
  rw [e, mul_one]
  have h1 : (2 * Real.pi * (n : ℝ))⁻¹ ≤ (2 * Real.pi * ((j β : ℝ) + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have h2 : Real.exp (-A ^ 2 / 2) ≤ Real.exp (-A ^ 2 / (2 * ((j β : ℝ) + 1))) := by
    apply Real.exp_le_exp.2
    have h3 : A ^ 2 / (2 * ((j β : ℝ) + 1)) ≤ A ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg A) (by norm_num) (by linarith)
    rw [neg_div, neg_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (2 * Real.pi * ((j β : ℝ) + 1))⁻¹]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)

theorem main_existence_of_parameters {B : Type} [Fintype B] (j : B → ℕ) {ε n A ρ : ℝ} (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hn : 0 < n) (hjn : ∀ β, (j β : ℝ) + 1 ≤ n)
    (hA₁ : 1 ≤ A) (hAn : 20 * n ≤ A)
    (h_j_bound_2 : Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ Fintype.card B ≤ ε ^ 2 * ε ^ Fintype.card B)
    (hρ : 0 < ρ) (eps_ratio_le_rho : 5 * (ε / A) ≤ ρ)
    (htail : (∑ β, ((j β : ℝ) + 1)) / ρ ^ 2 ≤
      ε ^ 2 * ((gaussian_pair_density.integrand j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * (ε * (ε / A)) ^ Fintype.card B)) :
    ∀ σ, max 3 (8 / (ε * (ε * (ε / A)))) ≤ σ → ∃ P : valid_params_probabilistic_independence_bounds, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.base_change_data j (σ ^ 2) ∧
      (gaussian_pair_density.integrand j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * ((ε / A) / Fintype.card B) ^ Fintype.card B
        ≤ P.r * volume.real (simplex_x B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have error_nonzero : 0 < ν := by positivity
  have h_nu_le_eps : ν ≤ ε := div_le_self hε.le hA₁
  have h_a_nu_eq_eps : A * ν = ε := by rw [hν]; field_simp
  set c := (gaussian_pair_density.integrand j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => gaussian_pair_density.gaussian_pdf_pos _ one_pos _) (by positivity)
  intro σ h_convolution
  have h_sigma_ge_three : 3 ≤ σ := (le_max_left _ _).trans h_convolution
  have hσ : 0 < σ := by linarith
  have h_det_norm_lower_bound : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans h_convolution)
  let P : valid_params_probabilistic_independence_bounds :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (gaussian_pair_density.integrand j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using scaling_identity_pair_correlation_complexity j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos error_nonzero hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have delta_le_n : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have homogeneous_lift_valuation_coefficient_matrix_encoding := @main_volume_estimate P B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← h_a_nu_eq_eps]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, epsilon_at_most_one_over_hundred := hε', equiv_preserves_discriminant := rfl, cartan_matrix_positive_definite := mul_pos hA hσ
        tower_one_lower_bound := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        h_five_n_le_r := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        h_meas_bound := fun G hG hG' => homogeneous_lift_valuation_coefficient_matrix_encoding hG' (P.measurable_set_preimage_band_measure_sets_2 hG) (P.volume_formula_band_measure_sets_2 hΔ.le hG) ?_
        measurable_set_bound := fun G hG hG' => homogeneous_lift_valuation_coefficient_matrix_encoding hG' (P.measurable_set_preimage_band_measure_sets_3 hG) (P.volume_formula_band_measure_sets_3 hΔ.le hG) ?_
        tail := ?_
        s_nonneg_2 := show 0 ≤ A * σ / (2 * n) by positivity
        val_power_bound := fun β => ?_
        small := ?_ }
    · rintro ω ⟨boolean_component_weight, hx⟩ β
      have h₁ := boolean_component_weight β
      have h₂ := hG' _ hx β
      simp only [abs_ev, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨boolean_component_weight, hx⟩ β
      have h₁ := boolean_component_weight β
      have h₂ := hG' _ hx β
      simp only [abs_ev, valid_params_probabilistic_independence_bounds.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (gaussian_pair_density.gaussian_tail_bound_gaussian_pair_density_3 j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (h_nu_le_eps.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_j_bound_2 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (lower_bound_volume_simplex hN) hr₀.le

theorem trivial_parameter_existence_with_volume : parameter_existence_with_volume := by
  intro B _ j n ε hε hε' hn hjn
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  have h_j1_le_n : ∀ β, (j β : ℝ) + 1 ≤ n := fun β => by exact_mod_cast hjn β
  obtain ⟨hA₁, hAn, h_j_bound_2⟩ := threshold_lower_and_upper_bounds b n hn hε hε₁
  have h_diff_determinant := gaussian_lower_bound j n (sigma_bound b n ε) hjn
  have hA : 0 < sigma_bound b n ε := by linarith
  have error_nonzero : 0 < delta_ratio_pair_correlation_complexity b n ε := div_pos hε hA
  have delta_ratio_def : delta_ratio_pair_correlation_complexity b n ε = ε / sigma_bound b n ε := rfl
  set A := sigma_bound b n ε with ha_def_2
  set ν := delta_ratio_pair_correlation_complexity b n ε with hν
  set c := (gaussian_pair_density.integrand j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : scaled_om b n ε ≤ c := mul_le_mul_of_nonneg_right h_diff_determinant (by positivity)
  have h_sigma_on_closure : 0 < scaled_om b n ε := by
    have h1 : 0 < Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n) := by positivity
    exact mul_pos (pow_pos h1 _) (pow_pos (mul_pos hε error_nonzero) _)
  have hsum : (∑ β, ((j β : ℝ) + 1)) ≤ b * n := by
    calc (∑ β, ((j β : ℝ) + 1)) ≤ ∑ _β : B, (n : ℝ) := Finset.sum_le_sum fun β _ => h_j1_le_n β
      _ = b * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set D := ε ^ 2 * (scaled_om b n ε * (ε * ν) ^ b) with hD
  have hD0 : 0 < D := mul_pos (pow_pos hε 2) (mul_pos h_sigma_on_closure (pow_pos (mul_pos hε error_nonzero) _))
  set Y := (b * n : ℝ) / D with hY
  have log_height_nonneg_2 : 0 ≤ Y := div_nonneg (by positivity) hD0.le
  have h_rho_def_2 : threshold_max_pair_correlation_complexity b n ε = max (5 * ν) (Real.sqrt Y) := rfl
  have h_delta_bound_3 : 0 < threshold_max_pair_correlation_complexity b n ε := lt_of_lt_of_le (by positivity : (0:ℝ) < 5 * ν) ((le_max_left (5 * ν) (Real.sqrt Y)).trans_eq h_rho_def_2.symm)
  have y_le_threshold_sq : Y ≤ threshold_max_pair_correlation_complexity b n ε ^ 2 := by
    have h1 : Real.sqrt Y ≤ threshold_max_pair_correlation_complexity b n ε := (le_max_right (5 * ν) (Real.sqrt Y)).trans_eq h_rho_def_2.symm
    have h2 := Real.sq_sqrt log_height_nonneg_2
    nlinarith [Real.sqrt_nonneg Y]
  have htail : (∑ β, ((j β : ℝ) + 1)) / threshold_max_pair_correlation_complexity b n ε ^ 2 ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
    calc (∑ β, ((j β : ℝ) + 1)) / threshold_max_pair_correlation_complexity b n ε ^ 2 ≤ (b * n : ℝ) / threshold_max_pair_correlation_complexity b n ε ^ 2 :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ D := by
          rw [div_le_iff₀ (by positivity)]
          have h_d_le_pow : D * Y = b * n := by rw [hY]; field_simp
          nlinarith
      _ ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
          rw [hD, ← delta_ratio_def]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation (by positivity)) (by positivity)
  have eps_ratio_le_rho : 5 * (ε / A) ≤ threshold_max_pair_correlation_complexity b n ε := by rw [← delta_ratio_def]; exact (le_max_left (5 * ν) (Real.sqrt Y)).trans_eq h_rho_def_2.symm
  have boolean_component_weight : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨hA, mul_pos h_sigma_on_closure boolean_component_weight, fun σ hσ => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := main_existence_of_parameters j hε hε' quadratic_form_real_part_nonnegativity h_j1_le_n hA₁ hAn h_j_bound_2 h_delta_bound_3 eps_ratio_le_rho htail σ hσ
  refine ⟨P, h1, h2, h3, h4, h5, le_trans ?_ reduction_coordinate_height_dichotomy⟩
  show scaled_om b n ε * (ν / b) ^ b ≤ c * ((ε / A) / b) ^ b
  rw [← delta_ratio_def]
  exact mul_le_mul_of_nonneg_right nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation boolean_component_weight.le

end bounded_height_framework.E.pair_correlation_complexity
