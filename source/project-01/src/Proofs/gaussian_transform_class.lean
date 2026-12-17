import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

namespace bilinear_form_shift_operator
open Matrix Complex

private lemma add_mul_single_index_vector_analyticity (a b : ℝ) : e_anticommutation (a + b) = e_anticommutation a * e_anticommutation b := by
  simp only [e_anticommutation, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma bilinear_form_add_left_first {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    sigma_ratio E (x + y) z = sigma_ratio E x z + sigma_ratio E y z := by
  simp [sigma_ratio, add_dotProduct]

private lemma bilinear_form_add_right_second {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    sigma_ratio E x (y + z) = sigma_ratio E x y + sigma_ratio E x z := by
  simp [sigma_ratio, mulVec_add, dotProduct_add]

private lemma bilinear_form_continuous_bilinear_form_shift_operator {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y : ι → ℝ) :
    Continuous fun p : ι → ℝ => sigma_ratio E y p := by
  unfold sigma_ratio
  fun_prop

private lemma single_index_vector_continuous : Continuous e_anticommutation := by
  unfold e_anticommutation
  fun_prop

private lemma gaussian_shift_composition {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y z : ι → ℝ)
    (f : (ι → ℝ) → ℂ) : periodicity_data_structure E y (periodicity_data_structure E z f) = e_anticommutation (sigma_ratio E z y / 2) • periodicity_data_structure E (y + z) f := by
  funext p
  simp only [periodicity_data_structure, Pi.smul_apply, smul_eq_mul, bilinear_form_add_right_second, bilinear_form_add_left_first]
  rw [show p + y + z = p + (y + z) by abel, ← mul_assoc, ← mul_assoc, ← add_mul_single_index_vector_analyticity, ← add_mul_single_index_vector_analyticity]
  congr 2
  ring

private lemma gaussian_transform_preserves_class {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) (hf : structure_differentiable_at_zero E J f) : structure_differentiable_at_zero E J (periodicity_data_structure E y f) where
  cont := by
    have h1 := (single_index_vector_continuous.comp ((bilinear_form_continuous_bilinear_form_shift_operator E y).div_const 2))
    have h2 := hf.cont.comp (continuous_id.add continuous_const : Continuous fun p : ι → ℝ => p + y)
    exact h1.mul h2
  zero_adjoined_range q w := by
    rw [gaussian_shift_composition]
    have h := (hf.zero_adjoined_range (q + y) w).const_mul (e_anticommutation (sigma_ratio E y q / 2))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h

private lemma linear_combination_preserves_class {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ)
    (hf : ∀ i, structure_differentiable_at_zero E J (f i)) : structure_differentiable_at_zero E J fun p => ∑ i, ξ i * f i p where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).cont
  zero_adjoined_range q w := by
    have h : (fun t : ℂ => periodicity_data_structure E q (fun p => ∑ i, ξ i * f i p) (cons_bit J t w) *
        exp ((Real.pi * ‖t‖ ^ 2 * squared_norm_vector E J w / 2 : ℝ) : ℂ)) = fun t : ℂ => ∑ i, ξ i *
          (periodicity_data_structure E q (f i) (cons_bit J t w) * exp ((Real.pi * ‖t‖ ^ 2 * squared_norm_vector E J w / 2 : ℝ) : ℂ)) := by
      funext t
      simp only [periodicity_data_structure, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    exact Differentiable.fun_sum fun i _ => ((hf i).zero_adjoined_range q w).const_mul _

theorem index_type_main_holds : index_type_main := by
  intro ι _ _ E J
  exact ⟨gaussian_shift_composition E, fun y f hf => gaussian_transform_preserves_class E J y f hf, fun r ξ f hf => linear_combination_preserves_class E J r ξ f hf⟩

end bilinear_form_shift_operator
