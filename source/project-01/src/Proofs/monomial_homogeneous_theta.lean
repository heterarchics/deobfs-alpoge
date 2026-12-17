module
public import Proofs.gaussian_theta_height_2
public import Proofs.frame_norm_inequalities
public import Proofs.matrix_shift_nonvanishing
public import Proofs.homog_poly_height_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def monomial_from_embedding {M : ℕ} (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (r : ℕ) (a : derivation_rank_kernel_structure g M) :
    MvPolynomial (derivation_rank_kernel_structure g M) ℚ :=
  (∏ s, MvPolynomial.X (σ s)) * MvPolynomial.X a ^ r

theorem monomial_is_homogeneous_gaussian_theta_transformations {M : ℕ} (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (r : ℕ)
    (a : derivation_rank_kernel_structure g M) : (monomial_from_embedding σ r a).IsHomogeneous (4 ^ g + r) := by
  have H_product_rule : (∏ s, (MvPolynomial.X (σ s) : MvPolynomial (derivation_rank_kernel_structure g M) ℚ)).IsHomogeneous
      (∑ _s : derivation_rank_kernel_structure g 2, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun s _ => MvPolynomial.isHomogeneous_X ℚ (σ s)
  have house_pow_le_pow_house := (MvPolynomial.isHomogeneous_X ℚ a).pow r
  rw [Finset.sum_const, Finset.card_univ, card_eq_four_pow_g, smul_eq_mul, mul_one] at H_product_rule
  rw [one_mul] at house_pow_le_pow_house
  exact H_product_rule.mul house_pow_le_pow_house

theorem monomial_aeval_formula {M : ℕ} (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (r : ℕ)
    (a : derivation_rank_kernel_structure g M) (f : derivation_rank_kernel_structure g M → ℂ) :
    MvPolynomial.aeval f (monomial_from_embedding σ r a) = (∏ s, f (σ s)) * f a ^ r := by
  simp [monomial_from_embedding, map_prod]

theorem norm_bound_implies_growth_condition {M T r : ℕ} (hi : polynomial_integral_dependence g M) (hM : 0 < M) (h4 : 4 ∣ M) (hT : 0 < T)
    (hr : 4 ^ g + r = dimension_formula_g g * T) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, section_satisfies_quadrant_condition σ →
        ‖product_theta_series_over_sigma M τ σ‖ * ‖theta_series_zero_linear_term M τ‖ ^ r ≤ C * ‖extended_frame_determinant M τ‖ ^ T) :
    ∃ C' : ℕ → ℝ, relative_height_bound_gaussian_theta_transformations g M ((r : ℝ) / T) C' := by
  classical
  have key : ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, ∃ C_map_sigma_commute : ℝ, 0 ≤ C_map_sigma_commute ∧ (section_satisfies_quadrant_condition σ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* ℂ)
        (x : derivation_rank_kernel_structure g M → L) (w : Frame g M → L) (s t : ℂ), s ≠ 0 → t ≠ 0 → w ≠ 0 →
        (∀ a, s * φ (x a) = MvPolynomial.aeval (theta_series_zero_linear_term M τ) (monomial_from_embedding σ r a)) →
        (fun k => t * φ (w k)) = extended_frame_determinant M τ →
        Height.logHeight x ≤ T * Height.logHeight w + C_map_sigma_commute * Module.finrank ℚ L) := by
    intro σ
    by_cases hσ : section_satisfies_quadrant_condition σ
    · have hb : ∀ a : derivation_rank_kernel_structure g M, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ),
          (∀ j, (Q j).IsHomogeneous (j * T)) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
            MvPolynomial.aeval (theta_series_zero_linear_term M τ) (monomial_from_embedding σ r a) ^ m + ∑ j ∈ Finset.range m,
              MvPolynomial.aeval (extended_frame_determinant M τ) (Q (m - j)) *
                MvPolynomial.aeval (theta_series_zero_linear_term M τ) (monomial_from_embedding σ r a) ^ j = 0 := by
        intro a
        refine hi T (monomial_from_embedding σ r a) (hr ▸ monomial_is_homogeneous_gaussian_theta_transformations σ r a) ⟨C, fun τ hτ => ?_⟩
        rw [monomial_aeval_formula, norm_mul, norm_pow]
        refine le_trans ?_ (hC τ hτ σ hσ)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ a) r)
          (norm_nonneg _)
      choose m Q hQ heq using hb
      obtain ⟨C₀, hC₀, h_height_bound_13⟩ := bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.height_bound_from_polynomial_relations T m Q hQ
      refine ⟨C₀, hC₀, fun _ τ hτ L _ _ φ x w s t hs ht hw hx hW => h_height_bound_13 L φ x w s t hs ht hw fun a => ?_⟩
      rw [hx a, hW]
      exact heq a τ hτ
    · exact ⟨0, le_rfl, fun h => absurd h hσ⟩
  choose C_map_sigma_commute h_sigma_commute_2 h_sigma_commute using key
  refine ⟨fun d => (∑ σ, C_map_sigma_commute σ) * d / T, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨σ, hσ, hχ⟩ := matrix_embedding_nonvanishing hM h4 hτ
  obtain ⟨κ, hκ⟩ := hy
  obtain ⟨κ', hκ'⟩ := hw
  have hθ : ∀ c, theta_series_zero_linear_term M τ c = κ * i (algebraMap L L' (y c)) := fun c => by
    rw [hκ]; rfl
  have hχ' : ∀ s, theta_series_zero_linear_term M τ (σ s) ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mp hχ s (Finset.mem_univ s)
  have h_second_component_14 : κ ≠ 0 := by
    have h := hχ' default
    rw [hθ] at h
    exact left_ne_zero_of_mul h
  have h_map_ne_zero : ∀ s, algebraMap L L' (y (σ s)) ≠ 0 := fun s h => hχ' s (by rw [hθ, h, map_zero, mul_zero])
  have hθ₀ : theta_series_zero_linear_term M τ ≠ 0 := fun h => hχ' default (by rw [h]; rfl)
  have hpos : 0 < ‖product_theta_series_over_sigma M τ σ‖ * ‖theta_series_zero_linear_term M τ‖ ^ r :=
    mul_pos (norm_pos_iff.mpr hχ) (pow_pos (norm_pos_iff.mpr hθ₀) r)
  have h_min_model : extended_frame_determinant M τ ≠ 0 := by
    intro h
    have hb := hC τ hτ σ hσ
    rw [h, norm_zero, zero_pow hT.ne', mul_zero] at hb
    linarith
  have h_kappa_ne_zero : κ' ≠ 0 := by
    rintro rfl
    exact h_min_model (by rw [hκ', zero_smul])
  have hw₀ : w ≠ 0 := by
    rintro rfl
    apply h_min_model
    rw [hκ']
    ext k
    simp
  set χ : L' := ∏ s, algebraMap L L' (y (σ s)) with w_def_x
  have hχ₀ : χ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => h_map_ne_zero s
  have h_height_bound_13 := h_sigma_commute σ hσ τ hτ L' i (χ • (algebraMap L L' ∘ y) ^ r) w (κ ^ (4 ^ g + r)) κ'
    (pow_ne_zero _ h_second_component_14) h_kappa_ne_zero hw₀ (fun a => ?_) (by rw [hκ']; rfl)
  · rw [Height.logHeight_smul_eq_logHeight _ hχ₀, Height.logHeight_pow, bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.logHeight_extension_linear] at h_height_bound_13
    have hfr : Module.finrank ℚ L * Module.finrank L L' = Module.finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
    have hn : 0 < Module.finrank L L' := by
      refine Nat.pos_of_ne_zero fun h => ?_
      rw [h, mul_zero] at hfr
      exact (Module.finrank_pos (R := ℚ) (M := L')).ne' hfr.symm
    have base_change_fiber : (Module.finrank ℚ L' : ℝ) = Module.finrank ℚ L * Module.finrank L L' := by
      rw [← hfr]; push_cast; ring
    rw [base_change_fiber] at h_height_bound_13
    have hle : C_map_sigma_commute σ ≤ ∑ σ, C_map_sigma_commute σ := Finset.single_le_sum (fun σ _ => h_sigma_commute_2 σ) (Finset.mem_univ σ)
    have hnR : (0 : ℝ) < Module.finrank L L' := by exact_mod_cast hn
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hd : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hle' : C_map_sigma_commute σ * (Module.finrank ℚ L * Module.finrank L L') ≤
        (∑ σ, C_map_sigma_commute σ) * (Module.finrank ℚ L * Module.finrank L L') :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have log_bound : (r : ℝ) * (Module.finrank L L' * Height.logHeight y) ≤
        T * Height.logHeight w + (∑ σ, C_map_sigma_commute σ) * (Module.finrank ℚ L * Module.finrank L L') := by linarith
    unfold normalized_log_height_gaussian_theta_transformations_3
    rw [div_mul_eq_mul_div, div_add_div _ _ hnR.ne' hTR.ne', div_le_div_iff₀ hTR (by positivity)]
    nlinarith
  · rw [monomial_aeval_formula]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_eq_four_pow_g,
      Pi.smul_apply, Pi.pow_apply, Function.comp_apply, smul_eq_mul, map_mul, map_pow, map_prod, w_def_x]
    ring

theorem main_result_under_hypotheses_gaussian_theta_transformations_3 (hr : norm_scaling_conjecture) (hi : polynomial_dependence_eventually) : uniform_height_bound_existence_gaussian_theta_transformations_2 := by
  intro g _ ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈ε⁻¹⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨T, ht_def⟩ : ∃ T : ℕ, T = 4 ^ g * N := ⟨_, rfl⟩
  have hk : 1 ≤ dimension_formula_g g := by unfold dimension_formula_g; omega
  have h_pos_n : 0 < N := by omega
  have hT : 0 < T := by rw [ht_def]; positivity
  have h_dim_formula_bound : 4 ^ g ≤ dimension_formula_g g * T := by
    rw [ht_def]
    calc 4 ^ g ≤ 4 ^ g * N := Nat.le_mul_of_pos_right _ h_pos_n
      _ ≤ dimension_formula_g g * (4 ^ g * N) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, 4 ^ g + r = dimension_formula_g g * T := ⟨_, Nat.add_sub_of_le h_dim_formula_bound⟩
  obtain ⟨M₀, h_continuous_bound⟩ := norm_inequality_alternative_hypothesis hr g T r hr'
  obtain ⟨M₁, hM₁⟩ := hi g
  refine ⟨4 * (M₀ + M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  have hle : M₀ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  have hle₁ : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨C, hC⟩ := h_continuous_bound M hM hle h4
  obtain ⟨C', hC'⟩ := norm_bound_implies_growth_condition (hM₁ M hM hle₁ h4) hM h4 hT hr' hC
  refine ⟨C', fun τ hτ L L' _ _ _ _ _ i y w hy hw => le_trans ?_ (hC' τ hτ L L' i y w hy hw)⟩
  refine mul_le_mul_of_nonneg_right ?_ (Height.logHeight_nonneg y)
  have hrR : (r : ℝ) = dimension_formula_g g * T - 4 ^ g := by
    have : ((4 ^ g + r : ℕ) : ℝ) = ((dimension_formula_g g * T : ℕ) : ℝ) := by rw [hr']
    push_cast at this
    linarith
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hceil : ε⁻¹ ≤ ⌈ε⁻¹⌉₊ := Nat.le_ceil _
  have h_reduction_bound : (N : ℝ) = ⌈ε⁻¹⌉₊ + 1 := by rw [hN]; push_cast; ring
  have h_epsilon_bound : 1 ≤ ε * N := by
    rw [h_reduction_bound]
    have : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith
  have t_eq_four_pow_g_times_n : (T : ℝ) = 4 ^ g * N := by rw [ht_def]; push_cast; ring
  rw [hrR, le_div_iff₀ hTR, t_eq_four_pow_g_times_n]
  have pow_four_pos : (0 : ℝ) < 4 ^ g := by positivity
  nlinarith

end bounded_height_framework_2.gaussian_theta_transformations
