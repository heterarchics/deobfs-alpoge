module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private lemma gaussian_empty_dim (M : ℕ) (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ)
    (c : derivation_rank_kernel_structure 0 M) : theta_series_with_shift_gaussian_theta_transformations_3 M τ z c = 1 := by
  simp [theta_series_with_shift_gaussian_theta_transformations_3, tsum_fintype]

private lemma empty_coefficient_product_eq_one (M k : ℕ) (c : derivation_rank_kernel_structure 0 M) :
    twisting_factor M k c = 1 := by
  simp [twisting_factor]

theorem base_case_twisted_period_equivalence_at_zero : base_case_g_zero := by
  intro M hM φ k _ _ σ _ τ hτ
  refine ⟨τ, 1, hτ, ?_, fun P => ?_⟩
  · funext c
    simp [theta_series_zero_linear_term, gaussian_empty_dim, empty_coefficient_product_eq_one]
  · simp only [gaussian_empty_dim, empty_coefficient_product_eq_one, mul_one, eval_map]
    have h : eval₂ (φ : ℂ →+* ℂ) (fun _ => (1 : ℂ)) P = φ (eval (fun _ => 1) P) := by
      rw [show φ (eval (fun _ => 1) P) = (φ : ℂ →+* ℂ) (eval (fun _ => 1) P) from rfl,
        eval₂_comp]
      simp [Function.comp_def]
    rw [h, map_eq_zero_iff _ φ.injective]

end bounded_height_framework_2.gaussian_theta_transformations
