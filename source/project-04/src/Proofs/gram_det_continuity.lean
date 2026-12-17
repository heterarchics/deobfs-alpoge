import Proofs.cone_analytic_jacobian

noncomputable section

open Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.gram_determinant.gram_det_continuity

variable {N n : ℕ}

lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • y) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma fin_cons_smul (c : ℂ) (y : complex_vector_main_multivariable_approximation N) (V : Fin n → complex_vector_main_multivariable_approximation N) :
    (Fin.cons (c • y) (c • V) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) = c • (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma gram_det_smul (hG : weight_bound_properties) {k : ℕ} (c : ℂ) (B : Fin k → complex_vector_main_multivariable_approximation N) :
    gram_matrix_of_function (c • B) = ‖c‖ ^ (2 * k) * gram_matrix_of_function B := by
  have h := (hG N k).1 B |>.2.2 (c • (1 : Matrix (Fin k) (Fin k) ℂ))
  have hB : (fun a => ∑ b, (c • (1 : Matrix (Fin k) (Fin k) ℂ)) a b • B b) = c • B := by
    funext a
    simp [Matrix.smul_apply, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]
  rw [hB] at h
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, ← pow_mul, mul_comm k 2]

lemma continuous_gram_matrix_eval {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × complex_vector_main_multivariable_approximation k => product_upper_set (Matrix.of p.1) p.2 := by
  simp only [product_upper_set, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  fun_prop

lemma squared_norm_continuous_on_complex_vectors : Continuous fun v : complex_vector_main_multivariable_approximation N => squared_norm_sum_main_multivariable_approximation v := by
  unfold squared_norm_sum_main_multivariable_approximation
  fun_prop

lemma sum_transpose_symplectic_identity_continuity {k : ℕ} : Continuous fun B : Fin k → complex_vector_main_multivariable_approximation N => gram_matrix_of_function B := by
  unfold gram_matrix_of_function
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct, Pi.star_apply]
  fun_prop

lemma continuous_at_inner_product {y V : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) :
    ContinuousAt (fun q : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => normalized_schur_complement q.1 q.2) (y, V) := by
  have h1 : Continuous fun q : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => squared_norm_sum_main_multivariable_approximation q.1 * squared_norm_sum_main_multivariable_approximation q.2 - ‖star q.1 ⬝ᵥ q.2‖ ^ 2 := by
    unfold squared_norm_sum_main_multivariable_approximation
    simp only [dotProduct, Pi.star_apply]
    fun_prop
  have h2 : Continuous fun q : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => squared_norm_sum_main_multivariable_approximation q.1 ^ 2 :=
    (squared_norm_continuous_on_complex_vectors.comp continuous_fst).pow 2
  exact h1.continuousAt.div h2.continuousAt (pow_ne_zero _ (norm_pos_on_sphere hy).ne')

lemma cone_smul_second_arg {C : Cone N n} {y V : complex_vector_main_multivariable_approximation N} (h : C.busemann_retraction_structure y V) (c : ℂ) :
    C.busemann_retraction_structure y (c • V) := by
  intro j
  rw [dotProduct_smul, h j, smul_zero]

lemma gram_det_invertible_transform (hG : weight_bound_properties) {k : ℕ} {B : Fin k → complex_vector_main_multivariable_approximation N}
    (hB : LinearIndependent ℂ B) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.det ≠ 0) :
    LinearIndependent ℂ (fun a => ∑ b, M a b • B b) ∧
      gram_matrix_of_function (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * gram_matrix_of_function B := by
  have h := (hG N k).1 B
  have hg : gram_matrix_of_function (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * gram_matrix_of_function B := h.2.2 M
  refine ⟨?_, hg⟩
  have h' := ((hG N k).1 fun a => ∑ b, M a b • B b).2.1
  rw [← h', hg]
  exact mul_pos (by positivity) (h.2.1.mpr hB)

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.gram_determinant.gram_det_continuity
