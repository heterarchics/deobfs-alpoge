import Proofs.cone_analytic_jacobian

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.normalized_matrix_entry_ratio_2

variable {N : ℕ}

noncomputable def normalized_matrix_entry_ratio (i : Fin N × Fin N × Bool) (y : complex_vector_main_multivariable_approximation N) : ℝ :=
  (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re / squared_norm_sum_main_multivariable_approximation y

private theorem norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • y) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  simp [squared_norm_sum_main_multivariable_approximation, Finset.mul_sum, mul_pow]

private theorem norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have h1 : 0 < ‖y j‖ ^ 2 := by positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private theorem norm_sq_le_quadratic_form_cone_bound_implication_chain (y : complex_vector_main_multivariable_approximation N) (k : Fin N) : ‖y k‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation y :=
  Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ k)

private theorem norm_sq_smooth : ContDiff ℝ ∞ (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem numerator_smooth (i : Fin N × Fin N × Bool) :
    ContDiff ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re) := by
  have h1 : ContDiff ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => starRingEnd ℂ (y i.1)) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i.1)
  exact Complex.reCLM.contDiff.comp ((h1.mul contDiff_const).mul (contDiff_apply ℝ ℂ i.2.1))

theorem ratio_is_contDiff (i : Fin N × Fin N × Bool) : smooth_scale_invariant (normalized_matrix_entry_ratio i) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    exact ((numerator_smooth i).contDiffAt.div (f := fun y : complex_vector_main_multivariable_approximation N => _) norm_sq_smooth.contDiffAt
      (norm_pos_on_sphere (by simpa using hy)).ne').contDiffWithinAt
  · unfold normalized_matrix_entry_ratio
    rw [norm_sq_smul_norm_sq_properties_and_scaling]
    have norm_inv_two_complex_le_one : (‖c‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have : (starRingEnd ℂ ((c • y) i.1) * (if i.2.2 then I else 1) * (c • y) i.2.1) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [this, Complex.re_ofReal_mul, mul_div_mul_left _ _ norm_inv_two_complex_le_one]

theorem ratio_bounded_by_one (i : Fin N × Fin N × Bool) (y : complex_vector_main_multivariable_approximation N) : |normalized_matrix_entry_ratio i y| ≤ 1 := by
  unfold normalized_matrix_entry_ratio
  rcases eq_or_ne y 0 with rfl | hy
  · simp [squared_norm_sum_main_multivariable_approximation]
  have hp := norm_pos_on_sphere hy
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hc : ‖(if i.2.2 then I else 1 : ℂ)‖ = 1 := by split_ifs <;> simp
  rw [norm_mul, norm_mul, hc, mul_one, Complex.norm_conj]
  have h1 := norm_sq_le_quadratic_form_cone_bound_implication_chain y i.1
  have h2 := norm_sq_le_quadratic_form_cone_bound_implication_chain y i.2.1
  nlinarith [sq_nonneg (‖y i.1‖ - ‖y i.2.1‖), norm_nonneg (y i.1), norm_nonneg (y i.2.1)]

theorem diagonal_ratios_sum_to_one (y : complex_vector_main_multivariable_approximation N) (hy : y ≠ 0) : ∑ k, normalized_matrix_entry_ratio (k, k, false) y = 1 := by
  unfold normalized_matrix_entry_ratio
  rw [← Finset.sum_div, div_eq_one_iff_eq (norm_pos_on_sphere hy).ne']
  unfold squared_norm_sum_main_multivariable_approximation
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem complex_real_part_identity (z u v : ℂ) :
    z.re * (u * 1 * v).re + z.im * (u * I * v).re = (z * (u * v)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

private theorem double_sum_equals_inner_product_ratio (x w y : complex_vector_main_multivariable_approximation N) :
    ∑ i : Fin N × Fin N × Bool, (if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
        else (x i.1 * starRingEnd ℂ (w i.2.1)).re) * normalized_matrix_entry_ratio i y =
      (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / squared_norm_sum_main_multivariable_approximation y := by
  unfold normalized_matrix_entry_ratio
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  simp_rw [add_comm ((x _ * _).im * _), complex_real_part_identity]
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
    Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

theorem orthogonal_complement_existence_normalized_matrix_entry_ratio (x w : complex_vector_main_multivariable_approximation N) (hx : x ≠ 0) (hw : star w ⬝ᵥ x = 0) :
    ∃ p : Fin N × Fin N × Bool → ℝ, ∑ i, p i * normalized_matrix_entry_ratio i x = 0 ∧
      ∀ V, fderiv ℝ (fun y => ∑ i, p i * normalized_matrix_entry_ratio i y) x V = (star w ⬝ᵥ V).re := by
  refine ⟨fun i => if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
    else (x i.1 * starRingEnd ℂ (w i.2.1)).re, ?_, ?_⟩
  · rw [double_sum_equals_inner_product_ratio, hw]
    simp
  intro V
  simp_rw [double_sum_equals_inner_product_ratio]
  let A : complex_vector_main_multivariable_approximation N →L[ℝ] ℂ := ∑ k, star x k • (ContinuousLinearMap.proj k : complex_vector_main_multivariable_approximation N →L[ℝ] ℂ)
  let B : complex_vector_main_multivariable_approximation N →L[ℝ] ℂ := ∑ k, star w k • (ContinuousLinearMap.proj k : complex_vector_main_multivariable_approximation N →L[ℝ] ℂ)
  have hA : ∀ y, A y = star x ⬝ᵥ y := fun y => by
    simp [A, dotProduct]
  have hB : ∀ y, B y = star w ⬝ᵥ y := fun y => by
    simp [B, dotProduct]
  have hp := norm_pos_on_sphere hx
  have hconj : HasFDerivAt (fun y => starRingEnd ℂ (A y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A).hasFDerivAt
  have H_product_rule := hconj.mul B.hasFDerivAt
  have hnum := Complex.reCLM.hasFDerivAt.comp x H_product_rule
  have hinv : DifferentiableAt ℝ (fun y => (squared_norm_sum_main_multivariable_approximation y)⁻¹) x :=
    ((norm_sq_smooth.contDiffAt (x := x)).inv hp.ne').differentiableAt (by simp)
  have h_sum_bound_8 := hnum.mul hinv.hasFDerivAt
  have h_sum_elim_eq : (fun y => (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / squared_norm_sum_main_multivariable_approximation y) =
      (⇑Complex.reCLM ∘ ((fun y => starRingEnd ℂ (A y)) * ⇑B)) * fun y => (squared_norm_sum_main_multivariable_approximation y)⁻¹ := by
    funext y
    simp [hA, hB, div_eq_mul_inv]
  rw [h_sum_elim_eq, h_sum_bound_8.fderiv]
  have hxx : starRingEnd ℂ (star x ⬝ᵥ x) = (squared_norm_sum_main_multivariable_approximation x : ℂ) := by
    simp only [dotProduct, squared_norm_sum_main_multivariable_approximation, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
      Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.conj_mul']
  simp [hA, hB, hw, hxx]
  field_simp

theorem linear_independent_extension_normalized_matrix_entry_ratio {m : ℕ} (v : Fin m → complex_vector_main_multivariable_approximation N) (fatou_component : LinearIndependent ℂ v) (z : Fin m → ℂ) :
    ∃ u : complex_vector_main_multivariable_approximation N, ∀ a, u ⬝ᵥ v a = z a := by
  have hr : (Matrix.of v).rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have height_bound_bilinear : (Matrix.of v).row = v := rfl
    rw [height_bound_bilinear, finrank_span_eq_card fatou_component, Fintype.card_fin]
  have htop : LinearMap.range (Matrix.of v).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hr, Module.finrank_fin_fun]
  obtain ⟨u, hu⟩ : z ∈ LinearMap.range (Matrix.of v).mulVecLin := htop ▸ Submodule.mem_top
  refine ⟨u, fun a => ?_⟩
  rw [← hu, Matrix.mulVecLin_apply, dotProduct_comm]
  rfl

end bounded_height_framework.main_multivariable_approximation.normalized_matrix_entry_ratio_2
