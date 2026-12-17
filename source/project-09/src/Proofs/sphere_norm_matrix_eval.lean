import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.sphere_matrix_eval_smoothness

open matrix_constructions

variable {N R : ℕ}

private theorem norm_sq_smul_norm_sq_properties_and_scaling (a : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (a • y) = ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem matrix_eval_scale_invariant (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : complex_vector_main_multivariable_approximation N) :
    hermitian_matrix_from_polynomial c (a • y) = hermitian_matrix_from_polynomial c y := by
  have key : (fun p : Fin N × Fin N => (a • y) p.1 * star ((a • y) p.2) / (squared_norm_sum_main_multivariable_approximation (a • y) : ℂ)) =
      fun p => y p.1 * star (y p.2) / (squared_norm_sum_main_multivariable_approximation y : ℂ) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', norm_sq_smul_norm_sq_properties_and_scaling]
    push_cast
    have hn : (‖a‖ : ℂ) ^ 2 = a * star a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have ha' : a * star a ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr ha)
    rw [hn, show a * y p.1 * (star a * star (y p.2)) = a * star a * (y p.1 * star (y p.2)) by ring,
      mul_div_mul_left _ _ ha']
  ext i j
  simp only [hermitian_matrix_from_polynomial, Matrix.of_apply, key]

theorem matrix_eval_unit_norm_formula (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : complex_vector_main_multivariable_approximation N} (hy : squared_norm_sum_main_multivariable_approximation y = 1) :
    hermitian_matrix_from_polynomial c y = Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
  ext i j
  simp [hermitian_matrix_from_polynomial, hy]

theorem matrix_eval_smooth_on_punctured (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ContDiffOn ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => fun i j => hermitian_matrix_from_polynomial c y i j) {0}ᶜ := by
  have existence_special_eigenvector : ∀ p : Fin N × Fin N,
      ContDiffOn ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => y p.1 * star (y p.2) / (squared_norm_sum_main_multivariable_approximation y : ℂ)) {0}ᶜ := by
    intro p
    have h2 : ContDiff ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => y p.2) := contDiff_apply ℝ ℂ p.2
    have h1 : ContDiff ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => y p.1 * star (y p.2)) :=
      (contDiff_apply ℝ ℂ p.1).mul (Complex.conjCLE.contDiff.comp h2)
    have hn : ContDiff ℝ ∞ (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    have hinv : ContDiffOn ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => (squared_norm_sum_main_multivariable_approximation y)⁻¹) {0}ᶜ :=
      hn.contDiffOn.inv fun y hy => (norm_pos_on_sphere hy).ne'
    refine (hinv.smul h1.contDiffOn).congr fun y _ => ?_
    simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : MvPolynomial (Fin N × Fin N) ℂ, ContDiffOn ℝ ∞
      (fun y : complex_vector_main_multivariable_approximation N => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (squared_norm_sum_main_multivariable_approximation y : ℂ)) P) {0}ᶜ := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using contDiffOn_const
    | add P Q hP hQ => simpa using hP.add hQ
    | mul_X P p hP => simpa using hP.mul (existence_special_eigenvector p)
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => homogeneous_form_eval_diophantine_approximation_main_2 (c i j)

end bounded_height_framework.main_multivariable_approximation.sphere_matrix_eval_smoothness
