module
public import Proofs.adelic_height_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField

private theorem product_of_embeddings_norm_formula (L : Type) [Field L] [NumberField L] (c : L) :
    ∏ s : L →+* ℂ, ‖s c‖ = |(Algebra.norm ℚ c : ℝ)| := by
  classical
  have h : ‖algebraMap ℚ ℂ (Algebra.norm ℚ c)‖ = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ c‖ := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ c, norm_prod]
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun s => ‖s c‖)
      (fun σ => ‖σ c‖) fun _ => by simp [RingHom.equivRatAlgHom_apply], ← h,
    eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem sum_log_embeddings_equals_log_norm_main : sum_log_embeddings_equals_log_norm := by
  intro L _ _ c hc
  rw [← product_of_embeddings_norm_formula, Real.log_prod]
  intro s _
  rw [norm_ne_zero_iff]
  exact (map_ne_zero s).mpr hc

end bounded_height_framework_2.gaussian_theta_transformations
