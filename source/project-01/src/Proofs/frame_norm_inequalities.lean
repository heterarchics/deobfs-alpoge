module
public import Proofs.theta_norm_lower_bound
public import Proofs.theta_series_decay
public import Proofs.norm_scaling_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

theorem card_eq_four_pow_g (g : ℕ) : Fintype.card (derivation_rank_kernel_structure g 2) = 4 ^ g := by
  simp only [derivation_rank_kernel_structure, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

theorem norm_inequality_for_frames (g : ℕ) {c : ℝ} (hc : 0 < c) (T r : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
      ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, section_satisfies_quadrant_condition σ →
        ‖product_theta_series_over_sigma M τ σ‖ * ‖theta_series_zero_linear_term M τ‖ ^ r ≤ C * ‖extended_frame_determinant M τ‖ ^ T := by
  obtain ⟨M₁, K, hK, ideal_restriction_norm_bound⟩ := theta_lower_bound_large_m g hc
  obtain ⟨C₂, hθ⟩ := uniform_boundedness_of_discrete_sum g hc
  obtain ⟨C₁, c', hc', hχ⟩ := exponential_decay_estimate g hc
  refine ⟨max M₁ ⌈K * T / c'⌉₊, fun M hM h_continuous_bound h4 => ?_⟩
  obtain ⟨C₃, nd_coeff_result, hW⟩ := ideal_restriction_norm_bound M (le_trans (le_max_left _ _) h_continuous_bound)
  have kt_bound : K * T / (M : ℝ) ^ 2 ≤ c' := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : K * T / c' ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) h_continuous_bound)
    have h3 : c' * (M : ℝ) ≤ c' * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc'.le
    rw [div_le_iff₀ hc'] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T, fun τ hτ σ hσ => ?_⟩
  have ht : 0 ≤ trace_imaginary τ := Finset.sum_nonneg fun j _ => hc.le.trans (hτ.2.2.1 j)
  have exp_nilpotent_intertiner : Real.exp (-c' * trace_imaginary τ) ≤ Real.exp (-K * trace_imaginary τ / M ^ 2) ^ T := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (T : ℝ) * (-K * trace_imaginary τ / M ^ 2) = -(K * T / M ^ 2) * trace_imaginary τ := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right kt_bound ht]
  have hχ' : ‖product_theta_series_over_sigma M τ σ‖ ≤ max C₁ 0 * Real.exp (-c' * trace_imaginary τ) :=
    (hχ M hM h4 τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h_theta_5 : ‖theta_series_zero_linear_term M τ‖ ^ r ≤ max C₂ 0 ^ r :=
    pow_le_pow_left₀ (norm_nonneg _) ((hθ M τ hτ).trans (le_max_left _ _)) r
  have hW' : (C₃ * Real.exp (-K * trace_imaginary τ / M ^ 2)) ^ T ≤ ‖extended_frame_determinant M τ‖ ^ T :=
    pow_le_pow_left₀ (by positivity) (hW τ hτ) T
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have c3_pow_pos : 0 < C₃ ^ T := pow_pos nd_coeff_result T
  calc ‖product_theta_series_over_sigma M τ σ‖ * ‖theta_series_zero_linear_term M τ‖ ^ r
      ≤ max C₁ 0 * Real.exp (-c' * trace_imaginary τ) * max C₂ 0 ^ r :=
        mul_le_mul hχ' h_theta_5 (by positivity) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ ≤ max C₁ 0 * Real.exp (-K * trace_imaginary τ / M ^ 2) ^ T * max C₂ 0 ^ r := by gcongr
    _ = max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * (C₃ * Real.exp (-K * trace_imaginary τ / M ^ 2)) ^ T := by
        rw [mul_pow]; field_simp
    _ ≤ max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * ‖extended_frame_determinant M τ‖ ^ T :=
        mul_le_mul_of_nonneg_left hW' (by positivity)

theorem section_satisfies_quadrant_condition.conj {M : ℕ} {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M} (hσ : section_satisfies_quadrant_condition σ)
    (e : Equiv.Perm (derivation_rank_kernel_structure g M)) (e' : Equiv.Perm (derivation_rank_kernel_structure g 2))
    (he : ∀ a s, quadrant_condition a s → quadrant_condition (e a) (e' s)) :
    section_satisfies_quadrant_condition fun s => e (σ (e'.symm s)) := fun s => by
  have h := he _ _ (hσ (e'.symm s))
  rwa [Equiv.apply_symm_apply] at h

theorem norm_scaling_under_permutation {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ}
    (e : Equiv.Perm (derivation_rank_kernel_structure g M)) (e' : Equiv.Perm (derivation_rank_kernel_structure g 2))
    (hθ : ∀ a, ‖theta_series_zero_linear_term M τ a‖ = μ * ‖theta_series_zero_linear_term M τ' (e a)‖)
    (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) :
    ‖product_theta_series_over_sigma M τ σ‖ = μ ^ 4 ^ g * ‖product_theta_series_over_sigma M τ' fun s => e (σ (e'.symm s))‖ := by
  rw [product_theta_series_over_sigma, product_theta_series_over_sigma, norm_prod, norm_prod, Finset.prod_congr rfl fun s _ => hθ (σ s),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_eq_four_pow_g]
  congr 1
  exact Fintype.prod_equiv e' _ _ fun s => by rw [Equiv.symm_apply_apply]

theorem vector_norm_bound_via_map {ι ι' : Type*} [Fintype ι] [Fintype ι'] {x : ι → ℂ} {y : ι' → ℂ} {μ : ℝ}
    (hμ : 0 ≤ μ) (e : ι → ι') (h : ∀ a, ‖x a‖ = μ * ‖y (e a)‖) : ‖x‖ ≤ μ * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hμ (norm_nonneg _))).2 fun a => by
    rw [h a]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hμ

theorem frame_norm_lower_bound {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (e : Equiv.Perm (derivation_rank_kernel_structure g M))
    (hW : ∀ f : Frame g M, ‖extended_frame_determinant M τ f‖ = μ ^ dimension_formula_g g * ‖extended_frame_determinant M τ' (e ∘ f)‖) :
    μ ^ dimension_formula_g g * ‖extended_frame_determinant M τ'‖ ≤ ‖extended_frame_determinant M τ‖ := by
  have hk : 0 < μ ^ dimension_formula_g g := pow_pos hμ _
  rw [← le_div_iff₀' hk]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hk.le)).2 fun f => ?_
  rw [le_div_iff₀' hk]
  have hf : e ∘ (e.symm ∘ f) = f := funext fun x => e.apply_symm_apply (f x)
  have h := hW (e.symm ∘ f)
  rw [hf] at h
  rw [← h]
  exact norm_le_pi_norm _ _
theorem norm_inequality_alternative_hypothesis (h : norm_scaling_conjecture) (g T r : ℕ) (hr : 4 ^ g + r = dimension_formula_g g * T) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, section_satisfies_quadrant_condition σ →
        ‖product_theta_series_over_sigma M τ σ‖ * ‖theta_series_zero_linear_term M τ‖ ^ r ≤ C * ‖extended_frame_determinant M τ‖ ^ T := by
  obtain ⟨c, hc, h_main_bound_3⟩ := h g
  obtain ⟨M₀, h_continuous_bound⟩ := norm_inequality_for_frames g hc T r
  refine ⟨M₀, fun M hM m_le_m_sq h4 => ?_⟩
  obtain ⟨C, hC⟩ := h_continuous_bound M hM m_le_m_sq h4
  refine ⟨max C 0, fun τ hτ σ hσ => ?_⟩
  obtain ⟨τ', μ, e, e', hτ', hμ, he, hθ, hW⟩ := h_main_bound_3 M hM h4 τ hτ
  have hχ := norm_scaling_under_permutation e e' hθ σ
  have h_theta_eq : ‖theta_series_zero_linear_term M τ‖ ^ r ≤ μ ^ r * ‖theta_series_zero_linear_term M τ'‖ ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (vector_norm_bound_via_map hμ.le e hθ) r
  have h_witness_129 : (μ ^ dimension_formula_g g * ‖extended_frame_determinant M τ'‖) ^ T ≤ ‖extended_frame_determinant M τ‖ ^ T :=
    pow_le_pow_left₀ (mul_nonneg (pow_pos hμ _).le (norm_nonneg _)) (frame_norm_lower_bound hμ e hW) T
  have valuation_compat_3 : 0 ≤ max C 0 := le_max_right _ _
  have log_bound := (hC τ' hτ' _ (hσ.conj e e' he)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg (extended_frame_determinant M τ')) T))
  have mu_pow_nonneg : 0 ≤ μ ^ 4 ^ g := (pow_pos hμ _).le
  have mem_support_sum : 0 ≤ μ ^ (dimension_formula_g g * T) := (pow_pos hμ _).le
  calc ‖product_theta_series_over_sigma M τ σ‖ * ‖theta_series_zero_linear_term M τ‖ ^ r
      ≤ μ ^ 4 ^ g * ‖product_theta_series_over_sigma M τ' fun s => e (σ (e'.symm s))‖ *
          (μ ^ r * ‖theta_series_zero_linear_term M τ'‖ ^ r) := by
        rw [hχ]; exact mul_le_mul_of_nonneg_left h_theta_eq (mul_nonneg mu_pow_nonneg (norm_nonneg _))
    _ = μ ^ (dimension_formula_g g * T) *
          (‖product_theta_series_over_sigma M τ' fun s => e (σ (e'.symm s))‖ * ‖theta_series_zero_linear_term M τ'‖ ^ r) := by
        rw [← hr, pow_add]; ring
    _ ≤ μ ^ (dimension_formula_g g * T) * (max C 0 * ‖extended_frame_determinant M τ'‖ ^ T) :=
        mul_le_mul_of_nonneg_left log_bound mem_support_sum
    _ = max C 0 * (μ ^ dimension_formula_g g * ‖extended_frame_determinant M τ'‖) ^ T := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ max C 0 * ‖extended_frame_determinant M τ‖ ^ T := mul_le_mul_of_nonneg_left h_witness_129 valuation_compat_3

end bounded_height_framework_2.gaussian_theta_transformations
