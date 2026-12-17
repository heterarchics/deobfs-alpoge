import Proofs.viscosity_solution_equiv
import Proofs.density_matrix_constructions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.density_matrix_constructions

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_quadratic_form_identities

open bounded_height_framework.main_multivariable_approximation

variable {N R n : ℕ}

private theorem star_dot_self_eq_quadratic_form (v : complex_vector_main_multivariable_approximation N) : star v ⬝ᵥ v = (squared_norm_sum_main_multivariable_approximation v : ℂ) := by
  simp only [dotProduct, squared_norm_sum_main_multivariable_approximation, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem quadratic_form_change_of_basis_hermitian_quadratic_form_identities (s : Fin R → complex_vector_main_multivariable_approximation N) (c : Matrix (Fin R) (Fin R) ℂ) (η : complex_vector_main_multivariable_approximation N) :
    star η ⬝ᵥ density_matrix_from_vectors s c *ᵥ η = star (fun i => star η ⬝ᵥ s i) ⬝ᵥ c *ᵥ fun i => star η ⬝ᵥ s i := by
  simp only [density_matrix_from_vectors, sum_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h : (∑ x, η x * star (s i x)) = ∑ x, star (s i x) * η x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

private theorem norm_sq_eq_re_inner_x (w : complex_vector_main_multivariable_approximation n) : squared_norm_sum_main_multivariable_approximation w = (star w ⬝ᵥ w).re := by
  rw [star_dot_self_eq_quadratic_form, Complex.ofReal_re]

private theorem quadratic_form_identity_matrix (w : complex_vector_main_multivariable_approximation n) : product_upper_set (1 : Matrix (Fin n) (Fin n) ℂ) w = squared_norm_sum_main_multivariable_approximation w := by
  rw [product_upper_set, one_mulVec, norm_sq_eq_re_inner_x]

private theorem gram_matrix_hermitian (s : Fin R → complex_vector_main_multivariable_approximation N) {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) :
    (density_matrix_from_vectors s c).IsHermitian := by
  unfold density_matrix_from_vectors IsHermitian
  rw [conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← hc.apply i k]

private theorem rank_one_projection_hermitian (y : complex_vector_main_multivariable_approximation N) : (complement_matrix_density_matrix_constructions y).IsHermitian := by
  unfold complement_matrix_density_matrix_constructions IsHermitian
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private theorem hermitian_matrix_symmetric_inner {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian) (u v : complex_vector_main_multivariable_approximation N) :
    star v ⬝ᵥ E *ᵥ u = star (star u ⬝ᵥ E *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, hE.eq, dotProduct_mulVec]

private theorem hermitian_zero_if_quadratic_form_vanishes {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian)
    (h : ∀ v : complex_vector_main_multivariable_approximation N, (star v ⬝ᵥ E *ᵥ v).re = 0) : E = 0 := by
  have hasFDeriv_re_of_hasDerivAt : ∀ u v : complex_vector_main_multivariable_approximation N, (star u ⬝ᵥ E *ᵥ v).re = 0 := by
    intro u v
    have h1 := h (u + v)
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re, h u, h v] at h1
    rw [hermitian_matrix_symmetric_inner hE u v, Complex.star_def, Complex.conj_re] at h1
    linarith
  have cubic_diophantine_bound_for_helper_fn : ∀ u v : complex_vector_main_multivariable_approximation N, star u ⬝ᵥ E *ᵥ v = 0 := by
    intro u v
    have h2 := hasFDeriv_re_of_hasDerivAt u (Complex.I • v)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    refine Complex.ext (hasFDeriv_re_of_hasDerivAt u v) ?_
    simpa using h2
  ext i j
  have h3 := cubic_diophantine_bound_for_helper_fn (Pi.single i 1) (Pi.single j 1)
  simpa using h3

private theorem rank_one_orthogonal_annihilates {y : complex_vector_main_multivariable_approximation N} (hy : squared_norm_sum_main_multivariable_approximation y = 1) (v : complex_vector_main_multivariable_approximation N) :
    star y ⬝ᵥ complement_matrix_density_matrix_constructions y *ᵥ v = 0 := by
  rw [complement_matrix_density_matrix_constructions, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
    star_dot_self_eq_quadratic_form, hy]
  simp

private theorem rank_one_conjugation_identity (y : complex_vector_main_multivariable_approximation N) (D : Matrix (Fin N) (Fin N) ℂ) (v : complex_vector_main_multivariable_approximation N) :
    star v ⬝ᵥ (complement_matrix_density_matrix_constructions y * D * complement_matrix_density_matrix_constructions y) *ᵥ v = star (complement_matrix_density_matrix_constructions y *ᵥ v) ⬝ᵥ D *ᵥ (complement_matrix_density_matrix_constructions y *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, (rank_one_projection_hermitian y).eq]

private theorem rank_one_difference_vanishes {c : Matrix (Fin R) (Fin R) ℂ} {y : complex_vector_main_multivariable_approximation N} {s : Fin R → complex_vector_main_multivariable_approximation N}
    {b : Fin n → complex_vector_main_multivariable_approximation N} (hy : squared_norm_sum_main_multivariable_approximation y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : complex_vector_main_multivariable_approximation N, ξ ⬝ᵥ y = 0 → squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ b j) = product_upper_set c fun i => ξ ⬝ᵥ s i) :
    complement_matrix_density_matrix_constructions y * (density_matrix_from_vectors b 1 - density_matrix_from_vectors s c) * complement_matrix_density_matrix_constructions y = 0 := by
  refine hermitian_zero_if_quadratic_form_vanishes ?_ fun v => ?_
  · have hD : (density_matrix_from_vectors b 1 - density_matrix_from_vectors s c).IsHermitian :=
      (gram_matrix_hermitian b isHermitian_one).sub (gram_matrix_hermitian s hc)
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, (rank_one_projection_hermitian y).eq, hD.eq, Matrix.mul_assoc]
  · rw [rank_one_conjugation_identity]
    set η := complement_matrix_density_matrix_constructions y *ᵥ v
    have hη : star η ⬝ᵥ y = 0 := by
      rw [star_dotProduct, rank_one_orthogonal_annihilates hy, star_zero]
    have h := hb (star η) hη
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, quadratic_form_change_of_basis_hermitian_quadratic_form_identities, quadratic_form_change_of_basis_hermitian_quadratic_form_identities]
    rw [norm_sq_eq_re_inner_x] at h
    simp only [product_upper_set, one_mulVec] at h ⊢
    linarith

private theorem gram_matrix_identity_expansion (b : Fin n → complex_vector_main_multivariable_approximation N) :
    density_matrix_from_vectors b 1 = ∑ j, vecMulVec (b j) (star (b j)) := by
  simp [density_matrix_from_vectors, one_apply, ite_smul]

private theorem kernel_vector_left_annihilates {H : Matrix (Fin N) (Fin N) ℂ} {y : complex_vector_main_multivariable_approximation N} (h_elimination_bound : H *ᵥ y = 0) :
    H * complement_matrix_density_matrix_constructions y = H := by
  rw [complement_matrix_density_matrix_constructions, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, h_elimination_bound]
  simp

private theorem hermitian_kernel_left_annihilates {H : Matrix (Fin N) (Fin N) ℂ} {y : complex_vector_main_multivariable_approximation N} (hH : H.IsHermitian)
    (h_elimination_bound : H *ᵥ y = 0) : complement_matrix_density_matrix_constructions y * H = H := by
  have h : star y ᵥ* H = 0 := by
    rw [← hH.eq, ← star_mulVec, h_elimination_bound, star_zero]
  rw [complement_matrix_density_matrix_constructions, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, h]
  simp

private theorem rank_one_projection_formula (y v : complex_vector_main_multivariable_approximation N) : complement_matrix_density_matrix_constructions y *ᵥ v = v - (star y ⬝ᵥ v) • y := by
  rw [complement_matrix_density_matrix_constructions, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  simp

theorem hermitian_quadratic_form_identity {N R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {c : Matrix (Fin R) (Fin R) ℂ}
    {y : complex_vector_main_multivariable_approximation N} {s : Fin R → complex_vector_main_multivariable_approximation N} {b : Fin n → complex_vector_main_multivariable_approximation N} (hy : squared_norm_sum_main_multivariable_approximation y = 1) (hH : H.IsHermitian)
    (h_elimination_bound : H *ᵥ y = 0) (hc : c.IsHermitian)
    (hb : ∀ ξ : complex_vector_main_multivariable_approximation N, ξ ⬝ᵥ y = 0 → squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ b j) = product_upper_set c fun i => ξ ⬝ᵥ s i) :
    ∑ j, product_upper_set H (b j) = (H * density_matrix_from_vectors s c).trace.re := by
  have hsum : ∑ j, product_upper_set H (b j) = (H * density_matrix_from_vectors b 1).trace.re := by
    rw [gram_matrix_identity_expansion, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [product_upper_set, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have house_zero_eq_zero_house_function_and_theta_polynomials := rank_one_difference_vanishes hy hc hb
  have pred_trace : (H * (density_matrix_from_vectors b 1 - density_matrix_from_vectors s c)).trace = 0 := by
    calc (H * (density_matrix_from_vectors b 1 - density_matrix_from_vectors s c)).trace
        = (complement_matrix_density_matrix_constructions y * (H * complement_matrix_density_matrix_constructions y * (density_matrix_from_vectors b 1 - density_matrix_from_vectors s c))).trace := by
          rw [kernel_vector_left_annihilates h_elimination_bound, ← Matrix.mul_assoc, hermitian_kernel_left_annihilates hH h_elimination_bound]
      _ = (H * (complement_matrix_density_matrix_constructions y * (density_matrix_from_vectors b 1 - density_matrix_from_vectors s c) * complement_matrix_density_matrix_constructions y)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [house_zero_eq_zero_house_function_and_theta_polynomials, Matrix.mul_zero, trace_zero]
  rw [hsum]
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero] at pred_trace
  rw [pred_trace]

private theorem cons_decompose_hermitian_quadratic_form_identities (hG : weight_bound_properties) {y : complex_vector_main_multivariable_approximation N} (hy : squared_norm_sum_main_multivariable_approximation y = 1) (b : Fin n → complex_vector_main_multivariable_approximation N) :
    inner_product_of_up_maps_formula (Fin.cons y b : Fin (n + 1) → complex_vector_main_multivariable_approximation N) = inner_product_of_up_maps_formula (N := N) fun j => complement_matrix_density_matrix_constructions y *ᵥ b j := by
  have h_eval_pair : star y ⬝ᵥ y = 1 := by rw [star_dot_self_eq_quadratic_form, hy, Complex.ofReal_one]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a k =>
    if a = k then 1 else if k = 0 then -((Fin.cons 0 fun j => star y ⬝ᵥ b j : Fin (n + 1) → ℂ) a) else 0
  have height_bound_bilinear : (fun a => ∑ k, M a k • (Fin.cons y b : Fin (n + 1) → complex_vector_main_multivariable_approximation N) k) =
      Fin.cons y fun j => complement_matrix_density_matrix_constructions y *ᵥ b j := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [M]
    · simp [M, Fin.sum_univ_succ, Fin.succ_ne_zero, rank_one_projection_formula, Fin.succ_inj, sub_eq_neg_add]
  have det_bound_divisibility : M.det = 1 := by
    have hsub : M.submatrix Fin.succ Fin.succ = 1 := by
      ext a k
      simp [M, one_apply, Fin.succ_inj, Fin.succ_ne_zero]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub, det_one]
    simp [M, (Fin.succ_ne_zero _).symm]
  have homogeneous_scaling_identity := ((hG N (n + 1)).1 (Fin.cons y b)).2.2 M
  rw [height_bound_bilinear, det_bound_divisibility, norm_one, one_pow, one_mul] at homogeneous_scaling_identity
  rw [← homogeneous_scaling_identity, inner_product_of_up_maps_formula, inner_product_of_up_maps_formula, det_succ_row_zero, Fin.sum_univ_succ]
  have h_vanishing_ext : ∀ j, star y ⬝ᵥ complement_matrix_density_matrix_constructions y *ᵥ b j = 0 := fun j => rank_one_orthogonal_annihilates hy _
  simp [h_eval_pair, h_vanishing_ext]
  rfl

private theorem of_matrix_times_one (hG : weight_bound_properties) (B : Fin n → complex_vector_main_multivariable_approximation N) :
    normalized_submatrix_determinant_sum n (density_matrix_from_vectors B 1) = inner_product_of_up_maps_formula B := by
  set A : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l j => B j l
  have hA : density_matrix_from_vectors B 1 = A * Aᴴ := by
    rw [gram_matrix_identity_expansion]
    ext l m
    simp [A, mul_apply, vecMulVec_apply, Matrix.sum_apply]
  have h_det_formula : ∀ α : Fin n → Fin N, ((A * Aᴴ).submatrix α α).det.re = ‖reindexed_matrix_det B α‖ ^ 2 := by
    intro α
    have hsub : (A * Aᴴ).submatrix α α = A.submatrix α id * (A.submatrix α id)ᴴ := by
      ext a k
      simp [mul_apply]
    have hm : reindexed_matrix_det B α = (A.submatrix α id).det := by
      rw [reindexed_matrix_det, ← det_transpose]
      rfl
    rw [hsub, det_mul, det_conjTranspose, hm, Complex.star_def, Complex.mul_conj']
    norm_cast
  have h_log_factorial_bound := ((hG N n).1 B).1
  rw [normalized_submatrix_determinant_sum, hA]
  simp only [h_det_formula]
  have analytic_at_squared_norm : (∑ α, ‖reindexed_matrix_det B α‖ ^ 2) = squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) := rfl
  rw [analytic_at_squared_norm, ← h_log_factorial_bound]
  have hpos : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem cons_equals_conjugated_product {N R n : ℕ} (hG : weight_bound_properties) {c : Matrix (Fin R) (Fin R) ℂ}
    {y : complex_vector_main_multivariable_approximation N} {s : Fin R → complex_vector_main_multivariable_approximation N} {b : Fin n → complex_vector_main_multivariable_approximation N} (hy : squared_norm_sum_main_multivariable_approximation y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : complex_vector_main_multivariable_approximation N, ξ ⬝ᵥ y = 0 → squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ b j) = product_upper_set c fun i => ξ ⬝ᵥ s i) :
    inner_product_of_up_maps_formula (Fin.cons y b : Fin (n + 1) → complex_vector_main_multivariable_approximation N) = normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions y * density_matrix_from_vectors s c * complement_matrix_density_matrix_constructions y) := by
  have house_zero_eq_zero_house_function_and_theta_polynomials := rank_one_difference_vanishes hy hc hb
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] at house_zero_eq_zero_house_function_and_theta_polynomials
  have hP : complement_matrix_density_matrix_constructions y * density_matrix_from_vectors b 1 * complement_matrix_density_matrix_constructions y = density_matrix_from_vectors (fun j => complement_matrix_density_matrix_constructions y *ᵥ b j) 1 := by
    rw [gram_matrix_identity_expansion, gram_matrix_identity_expansion, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have boolean_component_weight : star (b j) ᵥ* complement_matrix_density_matrix_constructions y = star (complement_matrix_density_matrix_constructions y *ᵥ b j) := by
      rw [star_mulVec, (rank_one_projection_hermitian y).eq]
    rw [mul_vecMulVec, vecMulVec_mul, boolean_component_weight]
  rw [← house_zero_eq_zero_house_function_and_theta_polynomials, hP, of_matrix_times_one hG, cons_decompose_hermitian_quadratic_form_identities hG hy]

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_quadratic_form_identities
