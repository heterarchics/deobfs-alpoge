import Proofs.viscosity_solution_equiv
import Proofs.density_matrix_constructions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.density_matrix_constructions

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.sesquilinear_form_identities

open bounded_height_framework.main_multivariable_approximation

private lemma conj_mul_self_eq_one_of_unit_norm {a : ℂ} (ha : ‖a‖ = 1) : star a * a = 1 := by
  have h := Complex.conj_mul' a
  rw [ha] at h
  simpa using h

private lemma mul_conj_self_eq_one_of_unit_norm {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [mul_comm]; exact conj_mul_self_eq_one_of_unit_norm ha

theorem hermitian_form_scalar_mul {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (V : complex_vector_main_multivariable_approximation N) :
    product_upper_set H (a • V) = ‖a‖ ^ 2 * product_upper_set H V := by
  unfold product_upper_set
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul]
  have h : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star a = (starRingEnd ℂ) a from rfl, Complex.mul_conj']; push_cast; ring
  rw [smul_eq_mul, h, Complex.re_ofReal_mul]

theorem bilinear_form_unit_scalar_invariance {N R : ℕ} (s : Fin R → complex_vector_main_multivariable_approximation N) (c : Matrix (Fin R) (Fin R) ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    density_matrix_from_vectors (fun i => a • s i) c = density_matrix_from_vectors s c := by
  unfold density_matrix_from_vectors
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := mul_conj_self_eq_one_of_unit_norm ha
  calc a * s k l * (star a * star (s i m)) = (a * star a) * (s k l * star (s i m)) := by ring
    _ = s k l * star (s i m) := by rw [h, one_mul]

theorem sesquilinear_form_unit_scalar_invariance {N : ℕ} (y : complex_vector_main_multivariable_approximation N) {a : ℂ} (ha : ‖a‖ = 1) : complement_matrix_density_matrix_constructions (a • y) = complement_matrix_density_matrix_constructions y := by
  unfold complement_matrix_density_matrix_constructions
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := mul_conj_self_eq_one_of_unit_norm ha
  calc a * y l * (star a * star (y m)) = (a * star a) * (y l * star (y m)) := by ring
    _ = y l * star (y m) := by rw [h, one_mul]

theorem homogeneous_poly_eval_smul_cone_bound_implication_chain {N e : ℕ} {p : MvPolynomial (Fin N) ℂ} (hp : p.IsHomogeneous e) (a : ℂ)
    (y : complex_vector_main_multivariable_approximation N) : MvPolynomial.eval (a • y) p = a ^ e * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

section Pairing

variable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)

private lemma sesquilinear_form_bilinear_expansion (V W : complex_vector_main_multivariable_approximation N) :
    star (V + W) ⬝ᵥ H *ᵥ (V + W) =
      star V ⬝ᵥ H *ᵥ V + star V ⬝ᵥ H *ᵥ W + star W ⬝ᵥ H *ᵥ V + star W ⬝ᵥ H *ᵥ W := by
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring

private lemma sesquilinear_form_left_pull_scalar (a : ℂ) (V W : complex_vector_main_multivariable_approximation N) :
    star (a • V) ⬝ᵥ H *ᵥ W = star a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]

private lemma sesquilinear_form_right_pull_scalar (a : ℂ) (V W : complex_vector_main_multivariable_approximation N) :
    star V ⬝ᵥ H *ᵥ (a • W) = a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma hermitian_sesquilinear_form_conj_symmetry {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V W : complex_vector_main_multivariable_approximation N) :
    star W ⬝ᵥ H *ᵥ V = star (star V ⬝ᵥ H *ᵥ W) := by
  simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : star (H i j) = H j i := by
    have := congrFun (congrFun hH j) i
    rw [conjTranspose_apply] at this
    exact this
  rw [← h]; ring

private lemma hermitian_quadratic_form_real {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V : complex_vector_main_multivariable_approximation N) :
    (star V ⬝ᵥ H *ᵥ V).im = 0 := by
  have h := hermitian_sesquilinear_form_conj_symmetry hH V V
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

private lemma hermitian_form_vanishing_implies_zero {H : Matrix (Fin N) (Fin N) ℂ} (hQ : ∀ V : complex_vector_main_multivariable_approximation N, star V ⬝ᵥ H *ᵥ V = 0)
    (V W : complex_vector_main_multivariable_approximation N) : star V ⬝ᵥ H *ᵥ W = 0 := by
  have h1 := sesquilinear_form_bilinear_expansion H V W
  have h2 := sesquilinear_form_bilinear_expansion H V (I • W)
  rw [hQ, hQ, hQ] at h1
  rw [hQ, hQ, hQ, sesquilinear_form_left_pull_scalar, sesquilinear_form_right_pull_scalar] at h2
  have hs : star I = -I := by simp
  rw [hs] at h2
  have key : (2 * I) * (star V ⬝ᵥ H *ᵥ W) = 0 := by linear_combination (-I) * h1 - h2
  rcases mul_eq_zero.1 key with h | h
  · exfalso; simp at h
  · exact h

private lemma matrix_entry_via_basis_vectors_sesquilinear_form_identities (i j : Fin N) :
    H i j = star (Pi.single i (1 : ℂ) : complex_vector_main_multivariable_approximation N) ⬝ᵥ H *ᵥ (Pi.single j 1 : complex_vector_main_multivariable_approximation N) := by
  rw [mulVec_single]
  simp [dotProduct, Pi.single_apply]

end Pairing

theorem hermitian_matrix_determined_by_quadratic_form_sesquilinear_form_identities {N : ℕ} {H₁ H₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h : ∀ V, product_upper_set H₁ V = product_upper_set H₂ V) : H₁ = H₂ := by
  have hD : (H₁ - H₂).IsHermitian := h₁.sub h₂
  have hQ : ∀ V : complex_vector_main_multivariable_approximation N, star V ⬝ᵥ (H₁ - H₂) *ᵥ V = 0 := by
    intro V
    apply Complex.ext
    · have := h V
      unfold product_upper_set at this
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, this, sub_self, Complex.zero_re]
    · rw [hermitian_quadratic_form_real hD, Complex.zero_im]
  rw [← sub_eq_zero]
  ext i j
  rw [matrix_entry_via_basis_vectors_sesquilinear_form_identities (H₁ - H₂) i j, hermitian_form_vanishing_implies_zero hQ, Matrix.zero_apply]

theorem hermitian_eigenvalue_implies_eigenvector {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {y : complex_vector_main_multivariable_approximation N}
    (hH : H.IsHermitian) (h : ∀ (V : complex_vector_main_multivariable_approximation N) (a : ℂ), product_upper_set H (V + a • y) = product_upper_set H V) : H *ᵥ y = 0 := by
  have hy : product_upper_set H y = 0 := by
    have := h 0 1
    rw [zero_add, one_smul] at this
    rw [this]; simp [product_upper_set]
  have key : ∀ (V : complex_vector_main_multivariable_approximation N) (a : ℂ), (a * (star V ⬝ᵥ H *ᵥ y)).re = 0 := by
    intro V a
    have e := h V a
    unfold product_upper_set at e hy
    rw [sesquilinear_form_bilinear_expansion, sesquilinear_form_left_pull_scalar, sesquilinear_form_right_pull_scalar, sesquilinear_form_left_pull_scalar, sesquilinear_form_right_pull_scalar,
      hermitian_sesquilinear_form_conj_symmetry hH V y] at e
    simp only [Complex.add_re] at e
    have hasFDeriv_re_of_hasDerivAt : (star a * (a * (star y ⬝ᵥ H *ᵥ y))).re = 0 := by
      rw [← mul_assoc, show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by
        rw [show star a = (starRingEnd ℂ) a from rfl, Complex.conj_mul']; push_cast; ring,
        Complex.re_ofReal_mul, hy, mul_zero]
    have hc : (star a * star (star V ⬝ᵥ H *ᵥ y)).re = (a * (star V ⬝ᵥ H *ᵥ y)).re := by
      rw [← star_mul', Complex.star_def, Complex.conj_re]
    linarith
  have hw : ∀ V : complex_vector_main_multivariable_approximation N, star V ⬝ᵥ H *ᵥ y = 0 := by
    intro V
    have h1 := key V 1
    have h2 := key V I
    rw [one_mul] at h1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h2
    exact Complex.ext (by rw [Complex.zero_re]; exact h1) (by rw [Complex.zero_im]; linarith)
  ext i
  have := hw (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using this

private lemma quadratic_form_eq_inner_product {N : ℕ} (y : complex_vector_main_multivariable_approximation N) : star y ⬝ᵥ y = ((squared_norm_sum_main_multivariable_approximation y : ℝ) : ℂ) := by
  simp only [dotProduct, squared_norm_sum_main_multivariable_approximation, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (y i) = (starRingEnd ℂ) (y i) from rfl, Complex.conj_mul']

private lemma outer_product_annihilates_unit_vector {N : ℕ} {y : complex_vector_main_multivariable_approximation N} (hy : squared_norm_sum_main_multivariable_approximation y = 1) : complement_matrix_density_matrix_constructions y *ᵥ y = 0 := by
  unfold complement_matrix_density_matrix_constructions
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, quadratic_form_eq_inner_product, hy]
  ext l
  simp

private lemma outer_product_is_hermitian {N : ℕ} (y : complex_vector_main_multivariable_approximation N) : (complement_matrix_density_matrix_constructions y)ᴴ = complement_matrix_density_matrix_constructions y := by
  unfold complement_matrix_density_matrix_constructions
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private lemma factorization_sesquilinear_form_identities {N R : ℕ} (s : Fin R → complex_vector_main_multivariable_approximation N) (c : Matrix (Fin R) (Fin R) ℂ) :
    density_matrix_from_vectors s c = Matrix.of (fun l k => s k l) * cᵀ * (Matrix.of (fun l k => s k l))ᴴ := by
  ext l m
  simp only [density_matrix_from_vectors, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    mul_apply, of_apply, transpose_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem outer_product_congruence_decomposition {N n R : ℕ} {y : complex_vector_main_multivariable_approximation N} {s : Fin R → complex_vector_main_multivariable_approximation N} {V : Fin n → complex_vector_main_multivariable_approximation N}
    (hy : squared_norm_sum_main_multivariable_approximation y = 1) (hs : ∀ i, s i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N))) :
    ∃ U : Matrix (Fin N) (Fin n) ℂ, ∃ M : Matrix (Fin R) (Fin n) ℂ, ∀ c : Matrix (Fin R) (Fin R) ℂ,
      complement_matrix_density_matrix_constructions y * density_matrix_from_vectors s c * complement_matrix_density_matrix_constructions y = U * (Mᴴ * cᵀ * M) * Uᴴ := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hs i)
  set P := complement_matrix_density_matrix_constructions y with h_p_def_3
  have hPs : ∀ k, P *ᵥ s k = ∑ a, g k a.succ • P *ᵥ V a := by
    intro k
    rw [← hg k, mulVec_sum, Fin.sum_univ_succ]
    simp only [mulVec_smul, Fin.cons_zero, Fin.cons_succ]
    rw [h_p_def_3, outer_product_annihilates_unit_vector hy, smul_zero, zero_add]
  refine ⟨Matrix.of fun l a => (P *ᵥ V a) l, Matrix.of fun i a => star (g i a.succ), fun c => ?_⟩
  set S : Matrix (Fin N) (Fin R) ℂ := Matrix.of fun l k => s k l
  set U : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l a => (P *ᵥ V a) l
  set M : Matrix (Fin R) (Fin n) ℂ := Matrix.of fun i a => star (g i a.succ)
  have h_weighted_homog_sum : P * S = U * Mᴴ := by
    ext l k
    have := congrFun (hPs k) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_apply, S, U, M, of_apply, conjTranspose_apply, star_star]
    rw [show (∑ m, P l m * s k m) = (P *ᵥ s k) l from rfl, this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hSP : Sᴴ * P = M * Uᴴ := by
    have := congrArg conjTranspose h_weighted_homog_sum
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h_p_def_3, outer_product_is_hermitian,
      ← h_p_def_3] at this
  rw [factorization_sesquilinear_form_identities]
  calc P * (S * cᵀ * Sᴴ) * P = (P * S) * cᵀ * (Sᴴ * P) := by simp only [Matrix.mul_assoc]
    _ = U * (Mᴴ * cᵀ * M) * Uᴴ := by rw [h_weighted_homog_sum, hSP]; simp only [Matrix.mul_assoc]

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.sesquilinear_form_identities
