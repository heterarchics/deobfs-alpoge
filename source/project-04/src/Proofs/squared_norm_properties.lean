import Proofs.subharmonic_viscosity

noncomputable section

namespace bounded_height_framework.main_multivariable_approximation.squared_norm_properties

open bounded_height_framework.main_multivariable_approximation

variable {N : ℕ}

theorem cone_squared_norm_nonnegativity (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v := by
  unfold squared_norm_sum_main_multivariable_approximation; positivity

theorem norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • y) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  unfold squared_norm_sum_main_multivariable_approximation; rw [Finset.mul_sum]; congr 1; ext i; simp [mul_pow]

theorem norm_sq_sub_le (a b : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (a - b) ≤ 2 * squared_norm_sum_main_multivariable_approximation a + 2 * squared_norm_sum_main_multivariable_approximation b := by
  unfold squared_norm_sum_main_multivariable_approximation; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a i) (b i)) 2
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

theorem inner_product_bound_squared_norm_properties (a b : complex_vector_main_multivariable_approximation N) : ‖star a ⬝ᵥ b‖ ≤ squared_norm_sum_main_multivariable_approximation a + squared_norm_sum_main_multivariable_approximation b := by
  unfold squared_norm_sum_main_multivariable_approximation dotProduct
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖), norm_nonneg (a i), norm_nonneg (b i)]

theorem norm_sq_bound_by_norm {M : ℝ} {v : complex_vector_main_multivariable_approximation N} (h : ‖v‖ ≤ M) : squared_norm_sum_main_multivariable_approximation v ≤ N * M ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans h) 2
    _ = N * M ^ 2 := by simp

theorem norm_sq_sub_smul_expand (a b : complex_vector_main_multivariable_approximation N) (c : ℂ) :
    squared_norm_sum_main_multivariable_approximation (a - c • b) = squared_norm_sum_main_multivariable_approximation a + ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation b - 2 * (c * star (star b ⬝ᵥ a)).re := by
  unfold squared_norm_sum_main_multivariable_approximation dotProduct
  rw [star_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, star_mul']
  ring

theorem norm_squared_upper_bound_norm_integral_bounds_2 (v : complex_vector_main_multivariable_approximation N) : ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) ^ 2 := by gcongr
    _ = squared_norm_sum_main_multivariable_approximation v := Real.sq_sqrt h0

theorem squared_norm_continuous_on_complex_vectors : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem norm_sq_ne_zero {v : complex_vector_main_multivariable_approximation N} (fatou_component : v ≠ 0) : squared_norm_sum_main_multivariable_approximation v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp fatou_component
  have h1 : 0 < ‖v i‖ ^ 2 := by positivity
  have h2 : ‖v i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  linarith

end bounded_height_framework.main_multivariable_approximation.squared_norm_properties
