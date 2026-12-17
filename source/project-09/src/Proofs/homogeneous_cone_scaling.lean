import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.homogeneous_poly_scaling_and_cone_matrix

open matrix_constructions

variable {N n : ℕ}

theorem homogeneous_poly_scaling_gaussian_integral_polynomial {P : MvPolynomial (Fin N) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (a : ℂ)
    (y : complex_vector_main_multivariable_approximation N) : MvPolynomial.eval (a • y) P = a ^ e * MvPolynomial.eval y P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = e := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [total_coeff_degree]
  ring

theorem cone_matrix_nonzero_action (h_regularization : cone_regularization_property) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} {R e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.sos_certificate_condition δ φ e σ c) {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} (hX : C.bounded_orthonormal_frame T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {w : Fin n → ℂ} (hw : w ≠ 0) : (nonvanishing_extension σ L X z).mulVec w ≠ 0 := by
  intro h0
  apply hw
  have hframe := (hX.1 z hz).1
  have h_matrix_identity_2 := (hX.1 z hz).2
  have hy : X z ∈ C.cone_set := hframe.1
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (squared_norm_sum_main_multivariable_approximation (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have homogeneous_scaling_identity := ((h_regularization N n C.toCone).2.2 (X z) hy).1 a ha0
  have hnorm : squared_norm_sum_main_multivariable_approximation (a • X z) = 1 := by
    simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  have h_analytic_at_8 := hc.2 (a • X z) homogeneous_scaling_identity.1 hnorm
  set ℓ : complex_vector_main_multivariable_approximation N := ∑ b, w b • L z b.succ with hℓ
  have psi_single_dot_v_eq_psi_v : ∀ v : complex_vector_main_multivariable_approximation N, ℓ ⬝ᵥ v = ∑ b, w b * (L z b.succ ⬝ᵥ v) := by
    intro v
    simp only [hℓ, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  have hσ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (a • X z) (σ i l)) = 0 := by
    intro i
    have eval2_homogeneous_scaling_compatible_embedding_lifting : (fun l => MvPolynomial.eval (a • X z) (σ i l)) = a ^ e • fun l => MvPolynomial.eval (X z) (σ i l) :=
      funext fun l => homogeneous_poly_scaling_gaussian_integral_polynomial (hc.1 i l) a (X z)
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, dotProduct_smul, psi_single_dot_v_eq_psi_v]
    have hi := congrFun h0 i
    simp only [Matrix.mulVec, nonvanishing_extension, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [dotProduct, smul_eq_mul]
    rw [show (∑ b, w b * ∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) =
      ∑ b, (∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) * w b from
        Finset.sum_congr rfl fun b _ => mul_comm _ _, hi, mul_zero]
  let f : complex_vector_main_multivariable_approximation N →ₗ[ℂ] ℂ :=
    { toFun := fun v => ℓ ⬝ᵥ v
      map_add' := fun u v => dotProduct_add ℓ u v
      map_smul' := fun r v => by simp [dotProduct_smul] }
  have existence_of_differentiable_determinant_function : ∀ V, C.busemann_retraction_structure (a • X z) V → ℓ ⬝ᵥ V = 0 := by
    intro V hV
    have hmem := h_analytic_at_8.2.1 V hV
    have hle : Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (a • X z) (σ i l)) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun v ⟨i, hi⟩ => by
        rw [← hi]
        exact hσ i
    exact hle hmem
  funext b
  have hB : C.busemann_retraction_structure (X z) (B z b) := by
    have := hframe.2.1 b.succ
    simpa using this
  have h1 := existence_of_differentiable_determinant_function (B z b) (homogeneous_scaling_identity.2 _ hB)
  rw [psi_single_dot_v_eq_psi_v] at h1
  rw [Finset.sum_eq_single b] at h1
  · have h_place_height := h_matrix_identity_2 b.succ b.succ
    simp only [Fin.cons_succ, ite_true] at h_place_height
    rw [h_place_height, mul_one] at h1
    exact h1
  · intro b' _ hb'
    have h_place_height := h_matrix_identity_2 b'.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj, hb', ite_false] at h_place_height
    rw [h_place_height, mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

end bounded_height_framework.main_multivariable_approximation.homogeneous_poly_scaling_and_cone_matrix
