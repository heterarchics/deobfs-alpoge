import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions
import Proofs.sphere_norm_matrix_eval
import Proofs.homogeneous_cone_scaling

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.norm_sq_certificate

open matrix_constructions

variable {N n R : ℕ}

private theorem norm_sq_smul_norm_sq_properties_and_scaling (a : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (a • y) = ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem norm_sq_normalize {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ squared_norm_sum_main_multivariable_approximation (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := norm_pos_on_sphere hy
  refine ⟨Real.sqrt (squared_norm_sum_main_multivariable_approximation y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [norm_sq_smul_norm_sq_properties_and_scaling, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem eval_sigma_bound_under_certificate {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (h_regularization : cone_regularization_property) (hc : C.sos_certificate_condition δ φ e σ c) :
    ∀ y ∈ C.cone_set, ∀ i, C.busemann_retraction_structure y fun l => MvPolynomial.eval y (σ i l) := by
  intro y hy i
  obtain ⟨r, hr, norm_sq_eq_4⟩ := norm_sq_normalize hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • y ∈ C.cone_set := (((h_regularization N n C.toCone).2.2 y hy).1 _ hr0).1
  have htu := (hc.2 _ hu norm_sq_eq_4).1 i
  have h_r_le_r_prime : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h_bound_54 := (((h_regularization N n C.toCone).2.2 _ hu).1 _ h_r_le_r_prime).2 _ htu
  have h_y_le_u_sq : ((r : ℝ) : ℂ) • ((r⁻¹ : ℝ) : ℂ) • y = y := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [h_y_le_u_sq] at h_bound_54
  intro j
  have h := h_bound_54 j
  simp only [homogeneous_poly_scaling_and_cone_matrix.homogeneous_poly_scaling_gaussian_integral_polynomial (hc.1 i _)] at h
  have house_pow_le_pow_house : (((r⁻¹ : ℝ) : ℂ)) ^ e ≠ 0 := pow_ne_zero _ hr0
  have h' : ((r⁻¹ : ℝ) : ℂ) ^ e * (braid_vector (C.eqn j) y ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) = 0 := by
    rw [← h]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp h').resolve_left house_pow_le_pow_house

theorem matrix_pos_def_from_certificate (h_regularization : cone_regularization_property) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.sos_certificate_condition δ φ e σ c) {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} (hX : C.bounded_orthonormal_frame T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (Matrix.of (conjugated_product_matrix σ c L X z)).PosDef := by
  have hy : X z ∈ C.cone_set := (hX.1 z hz).1.1
  obtain ⟨r, hr, norm_sq_eq_4⟩ := norm_sq_normalize hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.cone_set := (((h_regularization N n C.toCone).2.2 _ hy).1 _ hr0).1
  have hpos := (hc.2 _ hu norm_sq_eq_4).2.2.1
  have hermitian_matrix_eq : hermitian_matrix_from_polynomial c (X z) = Matrix.of fun i j =>
      MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (c i j) := by
    rw [← sphere_matrix_eval_smoothness.matrix_eval_scale_invariant c hr0 (X z), sphere_matrix_eval_smoothness.matrix_eval_unit_norm_formula c norm_sq_eq_4]
  have hinj : Function.Injective (nonvanishing_extension σ L X z).mulVec := by
    intro w w' h
    by_contra kernel_nonzero
    exact homogeneous_poly_scaling_and_cone_matrix.cone_matrix_nonzero_action h_regularization hc hX hz (sub_ne_zero.mpr kernel_nonzero)
      (by rw [Matrix.mulVec_sub, h, sub_self])
  have hP := Matrix.PosDef.conjTranspose_mul_mul_same (hermitian_matrix_eq ▸ hpos) hinj
  convert hP using 1
  ext a b
  rfl

end bounded_height_framework.main_multivariable_approximation.norm_sq_certificate
