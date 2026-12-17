module
public import Proofs.theta_jacobian_derivatives
import Proofs.gauss_summability_theta

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix

private lemma injective_matrix_has_nonsingular_submatrix_gaussian_theta_transformations {ι : Type} [Fintype ι] {n : ℕ}
    (A : Matrix ι (Fin n) ℂ) (hA : ∀ a : Fin n → ℂ, A *ᵥ a = 0 → a = 0) :
    ∃ I : Fin n → ι, (A.submatrix I id).det ≠ 0 := by
  classical
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun a ha => hA a ha
  have hrank : Module.finrank ℂ (Submodule.span ℂ (Set.range A.row)) = n := by
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun]
  have h_deformation : Submodule.span ℂ (Set.range A.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, -, exists_integer_valued_element_sharing_kernel, hli⟩ := exists_linearIndependent' ℂ A.row
  let B := Module.Basis.mk hli (by rw [exists_integer_valued_element_sharing_kernel, h_deformation])
  let e : κ ≃ Fin n := B.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent ℂ fun j => A.submatrix (a ∘ e.symm) id j :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

private lemma frechet_deriv_quotient_rule {g : ℕ} {f h : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hf : DifferentiableAt ℂ f z) (hh : DifferentiableAt ℂ h z) (hz : h z ≠ 0)
    (v : Fin g → ℂ) :
    fderiv ℂ (fun w => f w / h w) z v =
      (h z * fderiv ℂ f z v - f z * fderiv ℂ h z v) / h z ^ 2 := by
  have hinv := (hasFDerivAt_inv hz).comp z hh.hasFDerivAt
  have H_product_rule := hf.hasFDerivAt.mul hinv
  simp only [div_eq_mul_inv]
  rw [show (fun w => f w * (h w)⁻¹) = f * ((fun x : ℂ => x⁻¹) ∘ h) from rfl,
    H_product_rule.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Function.comp_apply]
  field_simp
  ring

public theorem theta_derivatives_imply_jacobian_nonvanishing : implication_theta_derivatives_to_jacobian := by
  intro theta_deriv_indep g
  refine ⟨2, two_pos, fun M hM h2 τ hτ b z hb => ?_⟩
  have hind := theta_deriv_indep g M τ z (Nat.le_of_dvd hM h2) hτ
  have hdiff : ∀ c, DifferentiableAt ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z := fun c =>
    gaussian_integral_analysis.differentiability_of_complex_matrix_function hτ.2 c z
  let A : Matrix (shift_pair g M) (Fin g) ℂ := fun c k =>
    fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z (Pi.single k 1)
  have hA : ∀ a : Fin g → ℂ, A *ᵥ a = 0 → a = 0 := by
    intro a ha
    have key := Fintype.linearIndependent_iff.mp hind
      (fun s => s.elim
        (-∑ k, a k * fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z (Pi.single k 1))
        fun k => theta_series_with_shift_gaussian_theta_transformations_3 M τ z b * a k) ?_
    · funext k
      simpa [hb] using key (some k)
    · funext c
      have hc := congrFun ha c
      simp only [mulVec, dotProduct, A, frechet_deriv_quotient_rule (hdiff c) (hdiff b) hb,
        Pi.zero_apply] at hc
      rw [Fintype.sum_option]
      simp only [Option.elim, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        Pi.zero_apply, theta_function_gaussian_theta_transformations_3]
      have hb2 : theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ^ 2 ≠ 0 := pow_ne_zero _ hb
      rw [← mul_right_inj' hb2, mul_zero, Finset.mul_sum] at hc
      rw [← hc, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
      ring
  obtain ⟨I, hI⟩ := injective_matrix_has_nonsingular_submatrix_gaussian_theta_transformations A hA
  exact ⟨I, hI⟩

end bounded_height_framework.gaussian_theta_transformations
