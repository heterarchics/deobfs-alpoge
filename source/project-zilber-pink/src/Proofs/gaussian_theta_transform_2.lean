module
public import Proofs.gaussian_theta_transformations_6

public section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex MeasureTheory

variable {g : ℕ}

private theorem matrix_det_nonzero_gaussian_theta_transformations {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    τ.det ≠ 0 := by
  intro differentiability_of_matrix_determinant
  obtain ⟨v, boolean_component_weight, h_val_eq_shift⟩ := exists_mulVec_eq_zero_iff.mpr differentiability_of_matrix_determinant
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with h_y_def_4
  set a : Fin g → ℝ := fun j => (v j).re with ha
  set b : Fin g → ℝ := fun j => (v j).im with hb
  have hsym : ∀ i j, τ j i = τ i j := fun i j => hτ.1.apply i j
  have key : ∀ i j, (star (v i) * (τ i j * v j)).im =
      Y i j * (a i * a j + b i * b j) + (τ i j).re * (a i * b j - b i * a j) := by
    intro i j
    simp only [h_y_def_4, ha, hb, Matrix.map_apply, Complex.star_def, Complex.mul_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h0 : (star v ⬝ᵥ τ *ᵥ v).im = 0 := by rw [h_val_eq_shift, dotProduct_zero, Complex.zero_im]
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.im_sum, Pi.star_apply, key,
    Finset.sum_add_distrib] at h0
  have hanti : ∑ i, ∑ j, (τ i j).re * (a i * b j - b i * a j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym i j]
    ring
  have vec_dot_prop : a ⬝ᵥ Y *ᵥ a + b ⬝ᵥ Y *ᵥ b = ∑ i, ∑ j, Y i j * (a i * a j + b i * b j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hY : Y.PosDef := hτ.2
  have h_dot_product_nonneg := hY.posSemidef.dotProduct_mulVec_nonneg a
  have h_dot_product_nonneg_2 := hY.posSemidef.dotProduct_mulVec_nonneg b
  simp only [star_trivial] at h_dot_product_nonneg h_dot_product_nonneg_2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    apply boolean_component_weight
    funext j
    apply Complex.ext
    · simpa [ha] using congrFun hc.1 j
    · simpa [hb] using congrFun hc.2 j
  rcases hab with kernel_nonzero | kernel_nonzero
  · have hpos := hY.dotProduct_mulVec_pos kernel_nonzero
    simp only [star_trivial] at hpos
    linarith
  · have hpos := hY.dotProduct_mulVec_pos kernel_nonzero
    simp only [star_trivial] at hpos
    linarith

private theorem theta_function_poisson_summation {τ : Matrix (Fin g) (Fin g) ℂ} {h : ℂ}
    (hF : ∀ ξ : Fin g → ℝ,
      ∫ x : Fin g → ℝ, exp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (ξ j : ℂ))) =
        h⁻¹ * exp (-(Real.pi * I * ((fun j => (ξ j : ℂ)) ⬝ᵥ τ⁻¹ *ᵥ fun j => (ξ j : ℂ)))))
    (α β : Fin g → ℝ) (m : Fin g → ℤ) :
    ∫ x : Fin g → ℝ,
      exp (Real.pi * I * ((fun j => (x j : ℂ) + β j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + β j) +
        2 * Real.pi * I * ((fun j => (x j : ℂ) + β j) ⬝ᵥ fun j => ((-α) j : ℂ)) -
        2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ))) =
      h⁻¹ * exp (2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (β j : ℂ)) -
        Real.pi * I * ((fun j => (m j : ℂ) + α j) ⬝ᵥ τ⁻¹ *ᵥ fun j => (m j : ℂ) + α j)) := by
  set ξ : Fin g → ℝ := fun j => (m j : ℝ) + α j with hξ
  have h_complex_lift : (fun j => (ξ j : ℂ)) = fun j => (m j : ℂ) + α j := by
    funext j
    simp [hξ]
  have key := hF ξ
  rw [h_complex_lift] at key
  calc _ = ∫ x : Fin g → ℝ, exp (2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (β j : ℂ))) *
        exp (Real.pi * I * ((fun j => ((x + β) j : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((x + β) j : ℂ)) -
          2 * Real.pi * I * ((fun j => ((x + β) j : ℂ)) ⬝ᵥ fun j => (m j : ℂ) + α j)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have hy : (fun j => ((x + β) j : ℂ)) = (fun j => (x j : ℂ)) + fun j => (β j : ℂ) := by
          funext j
          simp
        have hx : (fun j => (x j : ℂ) + β j) = (fun j => (x j : ℂ)) + fun j => (β j : ℂ) := rfl
        have hα : (fun j => ((-α) j : ℂ)) = -fun j => (α j : ℂ) := by
          funext j
          simp
        have house_bound : (fun j => (m j : ℂ) + α j) = (fun j => (m j : ℂ)) + fun j => (α j : ℂ) :=
          rfl
        have hc1 := dotProduct_comm (fun j => (x j : ℂ)) (fun j => (m j : ℂ))
        have norm_inv_two_complex_le_one := dotProduct_comm (fun j => (β j : ℂ)) (fun j => (m j : ℂ))
        simp only
        rw [← exp_add, hy, hx, hα, house_bound]
        congr 1
        simp only [dotProduct_add, add_dotProduct, dotProduct_neg, mulVec_add]
        linear_combination (2 * Real.pi * I) * hc1 + (2 * Real.pi * I) * norm_inv_two_complex_le_one
    _ = exp (2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (β j : ℂ))) *
        ∫ y : Fin g → ℝ, exp (Real.pi * I * ((fun j => (y j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (y j : ℂ)) -
          2 * Real.pi * I * ((fun j => (y j : ℂ)) ⬝ᵥ fun j => (m j : ℂ) + α j)) := by
        rw [integral_const_mul]
        congr 1
        exact integral_add_right_eq_self (fun y : Fin g → ℝ =>
          exp (Real.pi * I * ((fun j => (y j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (y j : ℂ)) -
            2 * Real.pi * I * ((fun j => (y j : ℂ)) ⬝ᵥ fun j => (m j : ℂ) + α j))) β
    _ = _ := by
        rw [key, mul_left_comm, ← exp_add, sub_eq_add_neg]

theorem gaussian_theta_modular_transformation : main_theorem_implication_chain_1_gaussian_theta_transformations := by
  intro hG hP g τ hτ
  obtain ⟨h, hh, hF⟩ := hG g τ hτ
  refine ⟨h, hh, fun α β => ?_⟩
  have kernel_nonzero : h ≠ 0 := by
    rintro rfl
    apply matrix_det_nonzero_gaussian_theta_transformations hτ
    have differentiability_of_matrix_determinant : (-(I • τ)).det = 0 := by rw [← hh]; ring
    rw [← neg_smul, det_smul] at differentiability_of_matrix_determinant
    rcases mul_eq_zero.mp differentiability_of_matrix_determinant with h1 | h1
    · exact (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero) h1).elim
    · exact h1
  rw [hP g τ hτ β (-α)]
  unfold theta_series_with_shift_gaussian_theta_transformations_2
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have left_cancellation_x : ∀ E X : ℂ, h * E * (h⁻¹ * X) = E * X := fun E X => by
    rw [mul_comm h, mul_assoc, ← mul_assoc h, mul_inv_cancel₀ kernel_nonzero, one_mul]
  rw [theta_function_poisson_summation hF α β m, left_cancellation_x, ← exp_add]
  congr 1
  have e1 : ((fun j => (m j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) =
      ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (β j : ℂ)) + ((α ⬝ᵥ β : ℝ) : ℂ) := by
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, add_mul,
      Finset.sum_add_distrib]
  rw [neg_mulVec, dotProduct_neg, e1]
  ring

end bounded_height_framework.gaussian_theta_transformations
