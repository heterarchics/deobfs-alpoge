import Mathlib
import Proofs.mixed_fourier_transform
import Proofs.gaussian_integral_poisson
import Proofs.gaussian_integral_formula

namespace invariant_function_structure.mellin_transform_zeta.V_sum

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def fibonacci_map_zmod_p (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) (x : ℝ) : ℂ :=
  (if v ∈ A then (x : ℂ) else 1) * exp (-((Real.pi * y v.1 * x ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (x * b.1 v) : ℝ) : ℂ) * I)

private noncomputable def complex_place_gaussian_factor (y : InfinitePlace K → ℝ) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) (u : ℂ) : ℂ :=
  exp (-((Real.pi * (2 * y w.1) * ‖u‖ ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (2 * (u * b.2 w).re) : ℝ) : ℂ) * I)

private lemma cone_weighted_sum_identity (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b z : mixedSpace K) :
    gaussian_weighted_product K A y z * exp (-((2 * Real.pi * dirichlet_cross_term K z b : ℝ) : ℂ) * I) =
      (∏ v, fibonacci_map_zmod_p A y b v (z.1 v)) * ∏ w, complex_place_gaussian_factor y b w (z.2 w) := by
  simp only [fibonacci_map_zmod_p, complex_place_gaussian_factor, gaussian_weighted_product, dirichlet_cross_term]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, neg_add, ← Finset.sum_neg_distrib]
  ring

private lemma real_place_factor_integrable (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    Integrable (fibonacci_map_zmod_p A y b v) := by
  by_cases h : v ∈ A
  · refine (integrable_complex_gaussian_times_linear (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [fibonacci_map_zmod_p, h, ite_true]
  · refine (gaussian_exponential_integrable_gaussian_poisson_summation (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [fibonacci_map_zmod_p, h, ite_false, one_mul]

omit [NumberField K] in
private lemma complex_place_factor_integrable (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) : Integrable (complex_place_gaussian_factor y b w) :=
  integrable_gaussian_shifted (y w.1) (hy _) (b.2 w)

private lemma real_place_factor_integral (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    ∫ x, fibonacci_map_zmod_p A y b v x = (if v ∈ A then -I else 1) * (if v ∈ A then (((y v.1)⁻¹ : ℝ) : ℂ) else 1) *
      (if v ∈ A then ((b.1 v : ℝ) : ℂ) else 1) * ((y v.1 ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ)) := by
  by_cases h : v ∈ A
  · simp only [fibonacci_map_zmod_p, h, ite_true]
    rw [integral_complex_gaussian_times_linear (y v.1) (hy _) (b.1 v)]
    have h32 : y v.1 ^ (-(3 : ℝ) / 2) = y v.1 ^ (-(1 : ℝ) / 2) * (y v.1)⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) / 2 + (-1) by norm_num, Real.rpow_add (hy _),
        Real.rpow_neg_one]
    rw [h32]
    push_cast
    ring
  · simp only [fibonacci_map_zmod_p, h, ite_false, one_mul]
    rw [gaussian_integral_formula_gaussian_poisson_summation_2 (y v.1) (hy _) (b.1 v)]

omit [NumberField K] in
private lemma complex_place_factor_integral (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    ∫ u, complex_place_gaussian_factor y b w u = (((2 * y w.1)⁻¹ : ℝ) : ℂ) *
      exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) :=
  gaussian_integral_formula_gaussian_poisson_summation_3 (y w.1) (hy _) (b.2 w)

theorem global_gaussian_product_integrable (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    Integrable fun z ↦ gaussian_weighted_product K A y z * exp (-((2 * Real.pi * dirichlet_cross_term K z b : ℝ) : ℂ) * I) := by
  have h1 : Integrable (fun x : ({w : InfinitePlace K // w.IsReal} → ℝ) ↦ ∏ v, fibonacci_map_zmod_p A y b v (x v)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun v ↦ real_place_factor_integrable A y hy b v)
  have h2 : Integrable (fun u : ({w : InfinitePlace K // w.IsComplex} → ℂ) ↦ ∏ w, complex_place_gaussian_factor y b w (u w)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun w ↦ complex_place_factor_integrable y hy b w)
  have h3 := h1.mul_prod h2
  simp_rw [cone_weighted_sum_identity]
  exact h3

theorem gaussian_product_evaluation (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    mixed_space_fourier_transform K (gaussian_weighted_product K A y) b =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        gaussian_weighted_product K A (fun v ↦ (y v)⁻¹) b := by
  have exp_nilpotent_intertiner : (∏ v : {v : InfinitePlace K // v.IsReal},
        exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ))) *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) =
      exp (-((Real.pi * (∑ v, (y v.1)⁻¹ * b.1 v ^ 2 + ∑ w, 2 * (y w.1)⁻¹ * ‖b.2 w‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    push_cast
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc : ∀ t : ℝ, t ^ (-(2 : ℝ) / 2) = t⁻¹ := fun t ↦ by
    rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hL : mixed_space_fourier_transform K (gaussian_weighted_product K A y) b =
      (∏ v, ∫ x, fibonacci_map_zmod_p A y b v x) * ∏ w, ∫ u, complex_place_gaussian_factor y b w u := by
    unfold mixed_space_fourier_transform
    simp_rw [cone_weighted_sum_identity]
    have := integral_prod_mul (μ := (volume : Measure ({w : InfinitePlace K // w.IsReal} → ℝ)))
      (ν := (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)))
      (fun x ↦ ∏ v, fibonacci_map_zmod_p A y b v (x v)) (fun u ↦ ∏ w, complex_place_gaussian_factor y b w (u w))
    rw [integral_fintype_prod_volume_eq_prod (fun v ↦ fibonacci_map_zmod_p A y b v),
      integral_fintype_prod_volume_eq_prod (fun w ↦ complex_place_gaussian_factor y b w)] at this
    exact this
  rw [hL]
  simp only [real_place_factor_integral A y hy b, complex_place_factor_integral y hy b, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    Finset.prod_const]
  simp only [gaussian_weighted_product]
  rw [← exp_nilpotent_intertiner, prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, Nat.cast_ofNat, hc, mul_inv]
  push_cast
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, nrComplexPlaces]
  ring

end invariant_function_structure.mellin_transform_zeta.V_sum
