module
public import Proofs.gaussian_theta_transformations_7

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

public section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

private lemma decompose_complex_vector_real_parts {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_imag τ)
    (z : Fin g → ℂ) :
    ∃ x y : Fin g → ℝ, z = τ *ᵥ (fun j => (x j : ℂ)) + fun j => (y j : ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im
  have differentiability_of_matrix_determinant : IsUnit A.det := isUnit_iff_ne_zero.mpr hτ.2.det_pos.ne'
  set x : Fin g → ℝ := A⁻¹ *ᵥ fun j => (z j).im with hx
  have hasFDeriv_im_of_hasDerivAt : ∀ v : Fin g → ℝ, ∀ j, ((τ *ᵥ fun k => (v k : ℂ)) j).im = (A *ᵥ v) j := by
    intro v j
    simp [A, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
  have hAx : A *ᵥ x = fun j => (z j).im := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ differentiability_of_matrix_determinant, Matrix.one_mulVec]
  refine ⟨x, fun j => (z j - (τ *ᵥ fun k => (x k : ℂ)) j).re, ?_⟩
  funext j
  apply Complex.ext
  · simp
  · simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, add_zero]
    rw [hasFDeriv_im_of_hasDerivAt, hAx]

private lemma bounded_decomposition_with_integer_shift {g K : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hK : 0 < K)
    (hτ : symmetric_positive_definite_imag τ) (z : Fin g → ℂ) :
    ∃ x ∈ Set.Icc (0 : Fin g → ℝ) (fun _ => (K : ℝ)), ∃ y ∈ Set.Icc (0 : Fin g → ℝ)
      (fun _ => (K : ℝ)), ∃ p q : Fin g → ℤ,
        z = (τ *ᵥ (fun j => (x j : ℂ)) + fun j => (y j : ℂ)) + (K : ℂ) • shift_vector τ p q := by
  obtain ⟨x, y, rfl⟩ := decompose_complex_vector_real_parts τ hτ z
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have height_product_bound_height_invariance_and_dependence : ∀ t : ℝ, 0 ≤ t - K * ⌊t / K⌋ ∧ t - K * ⌊t / K⌋ ≤ K := by
    intro t
    have h1 := Int.floor_le (t / K)
    have h2 := Int.lt_floor_add_one (t / K)
    rw [le_div_iff₀ hK'] at h1
    rw [div_lt_iff₀ hK'] at h2
    constructor <;> nlinarith
  refine ⟨fun j => x j - K * ⌊x j / K⌋, ⟨fun j => (height_product_bound_height_invariance_and_dependence (x j)).1, fun j => (height_product_bound_height_invariance_and_dependence (x j)).2⟩,
    fun j => y j - K * ⌊y j / K⌋, ⟨fun j => (height_product_bound_height_invariance_and_dependence (y j)).1, fun j => (height_product_bound_height_invariance_and_dependence (y j)).2⟩,
    fun j => ⌊x j / K⌋, fun j => ⌊y j / K⌋, ?_⟩
  have hxs : (fun j => (x j : ℂ)) = (fun j => ((x j - K * ⌊x j / K⌋ : ℝ) : ℂ)) +
      (K : ℂ) • fun j => ((⌊x j / K⌋ : ℤ) : ℂ) := by
    funext j; push_cast; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have unique_derivation_implies_homogeneous_irreducibility : (fun j => (y j : ℂ)) = (fun j => ((y j - K * ⌊y j / K⌋ : ℝ) : ℂ)) +
      (K : ℂ) • fun j => ((⌊y j / K⌋ : ℤ) : ℂ) := by
    funext j; push_cast; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  conv_lhs => rw [hxs, unique_derivation_implies_homogeneous_irreducibility]
  rw [shift_vector, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  abel

private lemma periodic_function_bounded {g K : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hK : 0 < K)
    (hτ : symmetric_positive_definite_imag τ) (H : (Fin g → ℂ) → Fin g → ℂ) (hH : Continuous H)
    (hper : ∀ z p q, H (z + (K : ℂ) • shift_vector τ p q) = H z) :
    Bornology.IsBounded (Set.range H) := by
  set B := Set.Icc (0 : Fin g → ℝ) (fun _ => (K : ℝ))
  set G : (Fin g → ℝ) × (Fin g → ℝ) → Fin g → ℂ :=
    fun v => τ *ᵥ (fun j => (v.1 j : ℂ)) + fun j => (v.2 j : ℂ)
  have hG : Continuous G := by
    refine Continuous.add (Continuous.matrix_mulVec continuous_const ?_) ?_ <;>
      exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (by fun_prop))
  have hS : IsCompact (G '' (B ×ˢ B)) := (isCompact_Icc.prod isCompact_Icc).image hG
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hH.continuousOn
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, hx, y, hy, p, q, rfl⟩ := bounded_decomposition_with_integer_shift τ hK hτ z
  rw [hper]
  exact hC _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem periodic_differentiable_is_affine_main : periodic_differentiable_is_affine := by
  intro g K τ F hK hτ hF hper
  choose μ hμ using hper
  have bound_add_diophantine_approximation_bounds_7 : ∀ z w, F (z + w) = F z + (F w - F 0) := by
    intro z w
    set H : (Fin g → ℂ) → Fin g → ℂ := fun u => F (u + w) - F u with h_height_def
    have h_diff_on_ball_4 : Differentiable ℂ H := (hF.comp (differentiable_id.add_const w)).sub hF
    have h_lattice_invariant : ∀ u p q, H (u + (K : ℂ) • shift_vector τ p q) = H u := by
      intro u p q
      simp only [h_height_def]
      rw [show u + (K : ℂ) • shift_vector τ p q + w = u + w + (K : ℂ) • shift_vector τ p q by
        abel, hμ, hμ]
      abel
    have hb := periodic_function_bounded τ hK hτ H h_diff_on_ball_4.continuous h_lattice_invariant
    have h0 := h_diff_on_ball_4.apply_eq_apply_of_bounded hb z 0
    simp only [h_height_def, zero_add] at h0
    rw [← h0]
    abel
  set A : (Fin g → ℂ) → Fin g → ℂ := fun z => F z - F 0 with ha_def_2
  have additivity : ∀ z w, A (z + w) = A z + A w := by
    intro z w
    simp only [ha_def_2, bound_add_diophantine_approximation_bounds_7 z w]
    abel
  have normalized_cross_term : Differentiable ℂ A := hF.sub_const (F 0)
  set L := (AddMonoidHom.mk' A additivity).toRealLinearMap normalized_cross_term.continuous with hessian_def
  have h_witness_60 : ⇑L = A := by
    funext z
    rfl
  have h1 : HasFDerivAt A L 0 := by
    have := L.hasFDerivAt (x := 0)
    rwa [h_witness_60] at this
  have h2 : HasFDerivAt A ((fderiv ℂ A 0).restrictScalars ℝ) 0 :=
    (normalized_cross_term 0).hasFDerivAt.restrictScalars ℝ
  have hL := h1.unique h2
  have h_det_eq : ∀ z, A z = fderiv ℂ A 0 z := by
    intro z
    have := congrArg (fun T : (Fin g → ℂ) →L[ℝ] Fin g → ℂ => T z) hL
    simpa [h_witness_60] using this
  refine ⟨LinearMap.toMatrix' ((fderiv ℂ A 0 : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) :
    (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ), F 0, fun z => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe, ← h_det_eq]
  simp only [ha_def_2]
  abel

end bounded_height_framework.gaussian_theta_transformations
