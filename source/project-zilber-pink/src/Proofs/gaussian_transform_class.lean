import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

namespace bilinear_form_shift_operator
open Matrix Complex

private lemma add_mul_single_index_vector_analyticity (a b : ℝ) : exp_decay_factor (a + b) = exp_decay_factor a * exp_decay_factor b := by
  simp only [exp_decay_factor, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma bilinear_form_add_left_first {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    alternating_bilinear_form_siegel_parabolic_covering E (x + y) z = alternating_bilinear_form_siegel_parabolic_covering E x z + alternating_bilinear_form_siegel_parabolic_covering E y z := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, add_dotProduct]

private lemma bilinear_form_add_right_second {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    alternating_bilinear_form_siegel_parabolic_covering E x (y + z) = alternating_bilinear_form_siegel_parabolic_covering E x y + alternating_bilinear_form_siegel_parabolic_covering E x z := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, mulVec_add, dotProduct_add]

private lemma bilinear_form_continuous_bilinear_form_shift_operator {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y : ι → ℝ) :
    Continuous fun p : ι → ℝ => alternating_bilinear_form_siegel_parabolic_covering E y p := by
  unfold alternating_bilinear_form_siegel_parabolic_covering
  fun_prop

private lemma single_index_vector_continuous : Continuous exp_decay_factor := by
  unfold exp_decay_factor
  fun_prop

private lemma gaussian_shift_composition {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y z : ι → ℝ)
    (f : (ι → ℝ) → ℂ) : structure_morphism_data E y (structure_morphism_data E z f) = exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E z y / 2) • structure_morphism_data E (y + z) f := by
  funext p
  simp only [structure_morphism_data, Pi.smul_apply, smul_eq_mul, bilinear_form_add_right_second, bilinear_form_add_left_first]
  rw [show p + y + z = p + (y + z) by abel, ← mul_assoc, ← mul_assoc, ← add_mul_single_index_vector_analyticity, ← add_mul_single_index_vector_analyticity]
  congr 2
  ring

private lemma gaussian_transform_preserves_class {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) (hf : smooth_decay_condition E J f) : smooth_decay_condition E J (structure_morphism_data E y f) where
  cont := by
    have h1 := (single_index_vector_continuous.comp ((bilinear_form_continuous_bilinear_form_shift_operator E y).div_const 2))
    have h2 := hf.cont.comp (continuous_id.add continuous_const : Continuous fun p : ι → ℝ => p + y)
    exact h1.mul h2
  matrix_eq_entrywise q w := by
    rw [gaussian_shift_composition]
    have h := (hf.matrix_eq_entrywise (q + y) w).const_mul (exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E y q / 2))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h

private lemma sum_elim_preserves_property {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ)
    (hf : ∀ i, smooth_decay_condition E J (f i)) : smooth_decay_condition E J fun p => ∑ i, ξ i * f i p where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).cont
  matrix_eq_entrywise q w := by
    have h : (fun t : ℂ => structure_morphism_data E q (fun p => ∑ i, ξ i * f i p) (cons_bit J t w) *
        exp ((Real.pi * ‖t‖ ^ 2 * norm_sq_of_bounded_degree E J w / 2 : ℝ) : ℂ)) = fun t : ℂ => ∑ i, ξ i *
          (structure_morphism_data E q (f i) (cons_bit J t w) * exp ((Real.pi * ‖t‖ ^ 2 * norm_sq_of_bounded_degree E J w / 2 : ℝ) : ℂ)) := by
      funext t
      simp only [structure_morphism_data, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    exact Differentiable.fun_sum fun i _ => ((hf i).matrix_eq_entrywise q w).const_mul _

theorem index_type_main_holds : tree_edge := by
  intro ι _ _ E J
  exact ⟨gaussian_shift_composition E, fun y f hf => gaussian_transform_preserves_class E J y f hf, fun r ξ f hf => sum_elim_preserves_property E J r ξ f hf⟩

end bilinear_form_shift_operator
