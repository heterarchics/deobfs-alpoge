import Proofs.cone_bound_implication_chain
import Proofs.density_matrix_constructions
import Proofs.hermitian_quadratic_forms_2
import Proofs.psd_determinant_bounds
import Proofs.hermitian_polynomial_selection
import Proofs.sesquilinear_form_symmetry
import Proofs.hermitian_posdef_continuity
import Proofs.hermitian_gram_compatibility

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.density_matrix_constructions
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_quadratic_form_identities
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.psd_matrix_determinant_bounds
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_polynomial_selection
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.sesquilinear_form_identities
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_posdef_continuity
open bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.smooth_approximation_tools_2.hermitian_matrix_identities.linear_map_quadratic_form_extension

private def normalize_vector {P : ℕ} (u : complex_vector_main_multivariable_approximation P) : complex_vector_main_multivariable_approximation P := ((Real.sqrt (squared_norm_sum_main_multivariable_approximation u))⁻¹ : ℂ) • u

private theorem norm_sq_smul_norm_sq_properties_and_scaling {P : ℕ} (a : ℂ) (u : complex_vector_main_multivariable_approximation P) : squared_norm_sum_main_multivariable_approximation (a • u) = ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation u := by
  unfold squared_norm_sum_main_multivariable_approximation
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem positive_norm_nonzero {P : ℕ} {u : complex_vector_main_multivariable_approximation P} (hu : u ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  unfold squared_norm_sum_main_multivariable_approximation
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem normalize_has_unit_norm {P : ℕ} {u : complex_vector_main_multivariable_approximation P} (hu : u ≠ 0) : squared_norm_sum_main_multivariable_approximation (normalize_vector u) = 1 := by
  have hp := positive_norm_nonzero hu
  unfold normalize_vector
  rw [norm_sq_smul_norm_sq_properties_and_scaling, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem decompose_via_normalize {P : ℕ} {u : complex_vector_main_multivariable_approximation P} (hu : u ≠ 0) :
    u = (Real.sqrt (squared_norm_sum_main_multivariable_approximation u) : ℂ) • normalize_vector u := by
  have hs : (Real.sqrt (squared_norm_sum_main_multivariable_approximation u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (positive_norm_nonzero hu)).ne'
  unfold normalize_vector
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem normalize_commutes_unit_scalar {P : ℕ} (u : complex_vector_main_multivariable_approximation P) {a : ℂ} (ha : ‖a‖ = 1) :
    normalize_vector (a • u) = a • normalize_vector u := by
  unfold normalize_vector
  rw [norm_sq_smul_norm_sq_properties_and_scaling, ha, one_pow, one_mul, smul_comm]

private theorem normalize_continuous_at {P : ℕ} {u : complex_vector_main_multivariable_approximation P} (hu : u ≠ 0) : ContinuousAt normalize_vector u := by
  have hc : Continuous (squared_norm_sum_main_multivariable_approximation (ι := Fin P)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2
  have hs : (Real.sqrt (squared_norm_sum_main_multivariable_approximation u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (positive_norm_nonzero hu)).ne'
  show ContinuousAt (fun v : complex_vector_main_multivariable_approximation P => ((Real.sqrt (squared_norm_sum_main_multivariable_approximation v))⁻¹ : ℂ) • v) u
  exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)).continuousAt.inv₀ hs).smul
    continuousAt_id

private theorem gram_det_smul_head {N n : ℕ} (hG : weight_bound_properties) (a : ℂ) (u : complex_vector_main_multivariable_approximation N) (V : Fin n → complex_vector_main_multivariable_approximation N) :
    gram_matrix_of_function (Fin.cons (a • u) V : Fin (n + 1) → complex_vector_main_multivariable_approximation N) = ‖a‖ ^ 2 * gram_matrix_of_function (Fin.cons u V : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
  have h := ((hG N (n + 1)).1 (Fin.cons u V : Fin (n + 1) → complex_vector_main_multivariable_approximation N)).2.2
    (Matrix.diagonal (Fin.cons a fun _ => 1))
  have hB : (fun i => ∑ j, Matrix.diagonal (Fin.cons a fun _ => (1 : ℂ)) i j •
      (Fin.cons u V : Fin (n + 1) → complex_vector_main_multivariable_approximation N) j) = (Fin.cons (a • u) V : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
    funext i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hB, Matrix.det_diagonal, Fin.prod_univ_succ] at h
  simpa using h


private theorem evaluate_multilinear_map {N R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N)
    (c : complex_vector_main_multivariable_approximation R) : eval_polynomial_family σ y c = ∑ i, c i • fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [eval_polynomial_family, Finset.sum_apply]

private def eval_field_polynomials {N n : ℕ} (C : Pair N n) (y : complex_vector_main_multivariable_approximation N) (i : Fin C.R) : complex_vector_main_multivariable_approximation N :=
  fun l => MvPolynomial.eval y (C.field i l)

private def eval_value_polynomials {N n : ℕ} (C : Pair N n) (y : complex_vector_main_multivariable_approximation N) (i : Fin C.R) : complex_vector_main_multivariable_approximation C.P :=
  fun a => MvPolynomial.eval y (C.value i a)

private def eval_euler_polynomials {N n : ℕ} (C : Pair N n) (y : complex_vector_main_multivariable_approximation N) : complex_vector_main_multivariable_approximation C.P :=
  fun a => MvPolynomial.eval y (C.euler a)

private def pair_positive_definite_trace_bound {N n : ℕ} (C : Pair N n) (H : complex_vector_main_multivariable_approximation N → Fin N → Fin N → ℂ) (φ : complex_vector_main_multivariable_approximation N → ℝ)
    (y : complex_vector_main_multivariable_approximation N) (h : Matrix (Fin C.R) (Fin C.R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : complex_vector_main_multivariable_approximation C.R, m * squared_norm_sum_main_multivariable_approximation x ≤ (star x ⬝ᵥ h *ᵥ x).re) ∧
  (Matrix.of (H y) * density_matrix_from_vectors (eval_field_polynomials C y) h).trace.re < n ∧
  Real.exp (-φ y) / squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C y) < normalized_submatrix_determinant_sum n
    (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C y)) * density_matrix_from_vectors (eval_value_polynomials C y) h * complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C y)))

private theorem matrix_sum_decomposition_additive {N R : ℕ} (s : Fin R → complex_vector_main_multivariable_approximation N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    density_matrix_from_vectors s (c₁ + c₂) = density_matrix_from_vectors s c₁ + density_matrix_from_vectors s c₂ := by
  simp only [density_matrix_from_vectors, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem matrix_sum_decomposition_smul {N R : ℕ} (s : Fin R → complex_vector_main_multivariable_approximation N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    density_matrix_from_vectors s (t • c) = t • density_matrix_from_vectors s c := by
  simp only [density_matrix_from_vectors, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem quadratic_form_conjTranspose_eq_norm_sq {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : complex_vector_main_multivariable_approximation R) :
    product_upper_set (Sᴴ * S) w = squared_norm_sum_main_multivariable_approximation (S *ᵥ w) := by
  unfold product_upper_set squared_norm_sum_main_multivariable_approximation
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem real_scalar_mul_hermitian {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem quadratic_form_linear_combination_main_multivariable_approximation {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : complex_vector_main_multivariable_approximation R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem trace_re_linear_in_combo {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → complex_vector_main_multivariable_approximation N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * density_matrix_from_vectors s (a • c₁ + b • c₂)).trace.re = a * (A * density_matrix_from_vectors s c₁).trace.re + b * (A * density_matrix_from_vectors s c₂).trace.re := by
  rw [matrix_sum_decomposition_additive, matrix_sum_decomposition_smul, matrix_sum_decomposition_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]

private theorem squared_norm_continuous_on_complex_vectors {P : ℕ} : Continuous (squared_norm_sum_main_multivariable_approximation (ι := Fin P)) :=
  continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2


theorem prop_i_from_weight_and_hermitian_hypotheses : hermitian_matrix_identities := by
  intro h_weight_bound_6 h_regularization h_intro_30 height_with_unity_prepended N n C δ φ hsup
  obtain ⟨h_compact, -, -⟩ := h_regularization N n C.toPair.toCone
  obtain ⟨⟨H, h_continuous_on, hH⟩, ⟨index_three, corollary_Q⟩, -, -⟩ := height_with_unity_prepended N n C δ φ hsup.1
  set S : Set (complex_vector_main_multivariable_approximation N) := {y ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation y = 1} with h_s_def_3
  have hcf : ∀ y c, eval_polynomial_family C.field y c = ∑ i, c i • eval_field_polynomials C.toPair y i := fun y c => evaluate_multilinear_map _ _ _
  have h_s_c_ne_zero : ∀ y c, eval_polynomial_family C.value y c = ∑ i, c i • eval_value_polynomials C.toPair y i := fun y c => evaluate_multilinear_map _ _ _
  have h_intro_var_26 : ∀ y (c : Fin n → complex_vector_main_multivariable_approximation C.R), C.weierstrass_triple y c =
      Fin.cons (eval_euler_polynomials C.toPair y) fun j => ∑ i, c j i • eval_value_polynomials C.toPair y i := by
    intro y c
    simp only [Pair.weierstrass_triple, h_s_c_ne_zero]
    rfl
  have h_elimination_bound : ∀ y ∈ C.cone_set, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine hermitian_eigenvalue_implies_eigenvector ((hH y hy).1) fun V a => ?_
    have := ((corollary_Q y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hu0 : ∀ y ∈ S, eval_euler_polynomials C.toPair y ≠ 0 := by
    rintro y ⟨hy, hy1⟩ hu
    obtain ⟨-, -, existence_of_differentiable_determinant_function, ⟨c, h_smul_eq, hcu⟩, -⟩ := C.fibre y hy
    have h0 : eval_polynomial_family C.field y c = 0 := existence_of_differentiable_determinant_function c (hcu.trans hu)
    rw [h_smul_eq] at h0
    subst h0
    simp [squared_norm_sum_main_multivariable_approximation] at hy1
  have norm_sq_eq_4 : ∀ y ∈ S, 0 < squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y) := fun y hy => positive_norm_nonzero (hu0 y hy)
  have hv1 : ∀ y ∈ S, squared_norm_sum_main_multivariable_approximation (normalize_vector (eval_euler_polynomials C.toPair y)) = 1 := fun y hy => normalize_has_unit_norm (hu0 y hy)
  have h_compose_elim : ∀ y ∈ S, ∀ ξ : complex_vector_main_multivariable_approximation C.P, ξ ⬝ᵥ normalize_vector (eval_euler_polynomials C.toPair y) = 0 → ξ ⬝ᵥ eval_euler_polynomials C.toPair y = 0 := by
    intro y hy ξ hξ
    rw [decompose_via_normalize (hu0 y hy), dotProduct_smul, hξ, smul_zero]
  have gram_det_result : ∀ y ∈ S, ∀ V : Fin n → complex_vector_main_multivariable_approximation C.P, gram_matrix_of_function (Fin.cons (eval_euler_polynomials C.toPair y) V : Fin (n + 1) → complex_vector_main_multivariable_approximation C.P) =
      squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y) * gram_matrix_of_function (Fin.cons (normalize_vector (eval_euler_polynomials C.toPair y)) V : Fin (n + 1) → complex_vector_main_multivariable_approximation C.P) := by
    intro y hy V
    have h := gram_det_smul_head h_weight_bound_6 (Real.sqrt (squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y)) : ℂ) (normalize_vector (eval_euler_polynomials C.toPair y)) V
    rw [← decompose_via_normalize (hu0 y hy), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (norm_sq_eq_4 y hy).le] at h
    exact h
  have existence_of_differentiable_determinant_function : ∀ y ∈ C.cone_set, ∀ d : complex_vector_main_multivariable_approximation C.R, ∑ i, d i • eval_value_polynomials C.toPair y i = 0 →
      ∑ i, d i • eval_field_polynomials C.toPair y i = 0 := by
    intro y hy d hd
    have := (C.fibre y hy).2.2.1 d
    rw [hcf, h_s_c_ne_zero] at this
    exact this hd
  have h_sum_x_mul_pderiv : ∀ y ∈ S, ∃ d : complex_vector_main_multivariable_approximation C.R, ∑ i, d i • eval_value_polynomials C.toPair y i = normalize_vector (eval_euler_polynomials C.toPair y) ∧
      Matrix.of (H y) *ᵥ ∑ i, d i • eval_field_polynomials C.toPair y i = 0 := by
    intro y hy
    obtain ⟨d, bilinear_form_action_on_basis, h_forall_k_j⟩ := (C.fibre y hy.1).2.2.2.1
    rw [hcf] at bilinear_form_action_on_basis
    rw [h_s_c_ne_zero] at h_forall_k_j
    refine ⟨((Real.sqrt (squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y)))⁻¹ : ℂ) • d, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [h_forall_k_j]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [bilinear_form_action_on_basis, Matrix.mulVec_smul, h_elimination_bound y hy.1, smul_zero]
  have group_convolution_form : ∀ y ∈ C.cone_set, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → complex_vector_main_multivariable_approximation C.R), y ∈ S → h.IsHermitian →
      (∀ ξ : complex_vector_main_multivariable_approximation C.P, ξ ⬝ᵥ normalize_vector (eval_euler_polynomials C.toPair y) = 0 →
        squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ ∑ i, c j i • eval_value_polynomials C.toPair y i) = product_upper_set h fun i => ξ ⬝ᵥ eval_value_polynomials C.toPair y i) →
      ∑ j, C.submodule_x δ φ y (eval_polynomial_family C.field y (c j)) = (Matrix.of (H y) * density_matrix_from_vectors (eval_field_polynomials C.toPair y) h).trace.re := by
    intro y hy h c hyS hh hξ
    simp only [(hH y hy).2, hcf]
    exact hermitian_trace_identity (hv1 y hyS) (hH y hy).1 hh (existence_of_differentiable_determinant_function y hy) (h_sum_x_mul_pderiv y hyS) hξ
  have hΓ : ∀ y ∈ S, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → complex_vector_main_multivariable_approximation C.R), h.IsHermitian →
      (∀ ξ : complex_vector_main_multivariable_approximation C.P, ξ ⬝ᵥ normalize_vector (eval_euler_polynomials C.toPair y) = 0 →
        squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ ∑ i, c j i • eval_value_polynomials C.toPair y i) = product_upper_set h fun i => ξ ⬝ᵥ eval_value_polynomials C.toPair y i) →
      gram_matrix_of_function (C.weierstrass_triple y c) = squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y) * normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y)) *
        density_matrix_from_vectors (eval_value_polynomials C.toPair y) h * complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y))) := by
    intro y hy h c hh hξ
    rw [h_intro_var_26, gram_det_result y hy, cons_equals_conjugated_product h_weight_bound_6 (hv1 y hy) hh hξ]
  have hconv : ∀ y ∈ S, Convex ℝ {h | h.IsHermitian ∧ pair_positive_definite_trace_bound C.toPair H φ y h} := by
    rintro y hyS c₁ ⟨hh₁, ⟨m₁, hm₁, h_coeff_eq_11⟩, hΦ₁, h_equiv_3⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, h_m2_exists⟩, hΦ₂, proof_x⟩ a b ha hb hab
    have hy := hyS.1
    obtain ⟨c, hc⟩ := (h_intro_30 N n C.toPair y hy).1
    have h_in_span : ∀ i, eval_value_polynomials C.toPair y i ∈ Submodule.span ℂ (Set.range
        (Fin.cons (normalize_vector (eval_euler_polynomials C.toPair y)) fun j => ∑ k, c j k • eval_value_polynomials C.toPair y k :
          Fin (n + 1) → complex_vector_main_multivariable_approximation C.P)) := by
      intro i
      obtain ⟨a₀, a', hwa, -⟩ := ((h_intro_30 N n C.toPair y hy).2.1 c hc).1 (Pi.single i 1)
      have hwi : eval_polynomial_family C.value y (Pi.single i 1) = eval_value_polynomials C.toPair y i := by
        rw [h_s_c_ne_zero]
        simp [Pi.single_apply]
      have h_seq_limit_2 : eval_euler_polynomials C.toPair y ∈ Submodule.span ℂ (Set.range
          (Fin.cons (normalize_vector (eval_euler_polynomials C.toPair y)) fun j => ∑ k, c j k • eval_value_polynomials C.toPair y k :
            Fin (n + 1) → complex_vector_main_multivariable_approximation C.P)) := by
        have h0 : normalize_vector (eval_euler_polynomials C.toPair y) ∈ Submodule.span ℂ (Set.range
            (Fin.cons (normalize_vector (eval_euler_polynomials C.toPair y)) fun j => ∑ k, c j k • eval_value_polynomials C.toPair y k :
              Fin (n + 1) → complex_vector_main_multivariable_approximation C.P)) := Submodule.subset_span ⟨0, by simp⟩
        have h1 := Submodule.smul_mem _ (Real.sqrt (squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y)) : ℂ) h0
        rwa [← decompose_via_normalize (hu0 y hyS)] at h1
      rw [← hwi, hwa, h_intro_var_26, Fin.cons_zero]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ h_seq_limit_2)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
      simp [h_s_c_ne_zero]
    obtain ⟨U, M, conjunction_of_hyp⟩ := outer_product_congruence_decomposition (hv1 y hyS) h_in_span
    have hpos : 0 < Real.exp (-φ y) / squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y) := div_pos (Real.exp_pos _) (norm_sq_eq_4 y hyS)
    refine ⟨(real_scalar_mul_hermitian hh₁ a).add (real_scalar_mul_hermitian hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [quadratic_form_linear_combination_main_multivariable_approximation]
      nlinarith [mul_le_mul_of_nonneg_left (h_coeff_eq_11 x) ha, mul_le_mul_of_nonneg_left (h_m2_exists x) hb]
    · show (Matrix.of (H y) * density_matrix_from_vectors (eval_field_polynomials C.toPair y) (a • c₁ + b • c₂)).trace.re < n
      rw [trace_re_linear_in_combo]
      have h1 : a * (Matrix.of (H y) * density_matrix_from_vectors (eval_field_polynomials C.toPair y) c₁).trace.re ≤ a * n :=
        mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * density_matrix_from_vectors (eval_field_polynomials C.toPair y) c₂).trace.re ≤ b * n :=
        mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : complex_vector_main_multivariable_approximation C.R,
          m * squared_norm_sum_main_multivariable_approximation x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, h_mem_10⟩
        exact (hermitian_lower_bound_implies_posdef hc hm h_mem_10).posSemidef.transpose.conjTranspose_mul_mul_same M
      have h_pos_semidef_matrix : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y)) * density_matrix_from_vectors (eval_value_polynomials C.toPair y) c *
            complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y))) = (Mᴴ * cᵀ * M).det.re * gram_matrix_of_function (N := C.P) (fun a l => U l a) :=
        fun c hc => by rw [conjunction_of_hyp c, det_U_X_U_hermitian_formula h_weight_bound_6 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, h_coeff_eq_11⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, h_m2_exists⟩
      have h_rewritten := h_pos_semidef_matrix c₁ hP₁ ▸ h_equiv_3
      have hrewritten := h_pos_semidef_matrix c₂ hP₂ ▸ proof_x
      have h_det_eq_8 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < gram_matrix_of_function (N := C.P) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos h_det_eq_8 hg
        linarith
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_of_convex_combo_psd_strict (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos hpos hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 h_rewritten
          · simpa using (div_lt_iff₀ hg).2 hrewritten)
      have pos_semidef_sum : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) / squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y) < normalized_submatrix_determinant_sum n
        (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y)) * density_matrix_from_vectors (eval_value_polynomials C.toPair y) (a • c₁ + b • c₂) *
          complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y)))
      rw [h_pos_semidef_matrix _ pos_semidef_sum, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ h, pair_positive_definite_trace_bound C.toPair H φ y h →
      ∀ᶠ p in 𝓝 (y, h), p.1 ∈ S → pair_positive_definite_trace_bound C.toPair H φ p.1 p.2 := by
    rintro y hyS h ⟨⟨m, hm, h_mem_10⟩, hΦ, hΓ⟩
    have hy := hyS.1
    have eval2_homogeneous_scaling_compatible_embedding_lifting : Continuous fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => eval_field_polynomials C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.field i l)).comp continuous_fst
    have hwc : Continuous fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => eval_value_polynomials C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst
    have huc : Continuous fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => eval_euler_polynomials C.toPair p.1 :=
      continuous_pi fun l => (MvPolynomial.continuous_eval (C.euler l)).comp continuous_fst
    have hF : Continuous fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => density_matrix_from_vectors (eval_field_polynomials C.toPair p.1) p.2 :=
      (continuous_pair_map (N := N) (R := C.R)).comp (eval2_homogeneous_scaling_compatible_embedding_lifting.prodMk continuous_snd)
    have h_nested_poly_bounded : Continuous fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => density_matrix_from_vectors (eval_value_polynomials C.toPair p.1) p.2 :=
      Continuous.comp (g := fun q : (Fin C.R → complex_vector_main_multivariable_approximation C.P) × Matrix (Fin C.R) (Fin C.R) ℂ => density_matrix_from_vectors q.1 q.2)
        (f := fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => (eval_value_polynomials C.toPair p.1, p.2))
        continuous_pair_map (hwc.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}, p.1 ∈ C.cone_set := fun p hp => hp.1
    have split_factor : ContinuousWithinAt (fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, h) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, h)) (h_continuous_on y hy) continuous_fst.continuousWithinAt hT
    have h_continuous_14 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have continuous_within_at : ContinuousWithinAt (fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (Matrix.of (H p.1) * density_matrix_from_vectors (eval_field_polynomials C.toPair p.1) p.2).trace.re) {p | p.1 ∈ S} (y, h) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, h))
        (f := fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), density_matrix_from_vectors (eval_field_polynomials C.toPair p.1) p.2))
        h_continuous_14.continuousAt (split_factor.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        Real.exp (-φ p.1) / squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair p.1)) {p | p.1 ∈ S} (y, h) := by
      have : ContinuousWithinAt φ C.cone_set y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact ((this.comp continuous_fst.continuousWithinAt hT).neg.rexp).div
        (squared_norm_continuous_on_complex_vectors.comp huc).continuousWithinAt (norm_sq_eq_4 y hyS).ne'
    have hN : ContinuousAt (fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => normalize_vector (eval_euler_polynomials C.toPair p.1))
        (y, h) :=
      ContinuousAt.comp (g := normalize_vector) (f := fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => eval_euler_polynomials C.toPair p.1)
        (x := (y, h)) (normalize_continuous_at (hu0 y hyS)) huc.continuousAt
    have hq : Continuous fun q : complex_vector_main_multivariable_approximation C.P × Matrix (Fin C.P) (Fin C.P) ℂ =>
        normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions q.1 * q.2 * complement_matrix_density_matrix_constructions q.1) :=
      continuous_some_map.comp (((continuous_another_map.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
        (continuous_another_map.comp continuous_fst))
    have h_continuous_map : ContinuousAt (fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ => normalized_submatrix_determinant_sum n
        (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair p.1)) * density_matrix_from_vectors (eval_value_polynomials C.toPair p.1) p.2 *
          complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair p.1)))) (y, h) :=
      hq.continuousAt.comp (f := fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (normalize_vector (eval_euler_polynomials C.toPair p.1), density_matrix_from_vectors (eval_value_polynomials C.toPair p.1) p.2)) (hN.prodMk h_nested_poly_bounded.continuousAt)
    have h1 : ∀ᶠ p in 𝓝[{p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        (Matrix.of (H p.1) * density_matrix_from_vectors (eval_field_polynomials C.toPair p.1) p.2).trace.re < n :=
      continuous_within_at.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : complex_vector_main_multivariable_approximation N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        Real.exp (-φ p.1) / squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair p.1) < normalized_submatrix_determinant_sum n
          (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair p.1)) * density_matrix_from_vectors (eval_value_polynomials C.toPair p.1) p.2 *
            complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair p.1))) :=
      hφw.eventually_lt h_continuous_map.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, h)).eventually (posdef_persists_nearby_hermitian_posdef_continuity hm h_mem_10)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have kernel_nonzero : ∀ y ∈ S, ∃ h, h.IsHermitian ∧ pair_positive_definite_trace_bound C.toPair H φ y h := by
    intro y hyS
    have hy := hyS.1
    have hy1 := hyS.2
    obtain ⟨c, hc, h_c_exists_2, h_w_bound_4⟩ := hsup.2 y hy
    set S' : Matrix (Fin n) (Fin C.R) ℂ := Matrix.of c with hS'
    have hξ : ∀ ξ : complex_vector_main_multivariable_approximation C.P, squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ ∑ i, c j i • eval_value_polynomials C.toPair y i) =
        product_upper_set (S'ᴴ * S') fun i => ξ ⬝ᵥ eval_value_polynomials C.toPair y i := by
      intro ξ
      rw [quadratic_form_conjTranspose_eq_norm_sq]
      congr 1
      funext j
      rw [dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have h_hermitian_conj_mul : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    rw [group_convolution_form y hy (S'ᴴ * S') c hyS h_hermitian_conj_mul fun ξ _ => hξ ξ] at h_c_exists_2
    rw [hy1, one_pow, mul_one, hΓ y hyS (S'ᴴ * S') c h_hermitian_conj_mul fun ξ _ => hξ ξ] at h_w_bound_4
    have h_exp_bound_4 : Real.exp (-φ y) / squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y) < normalized_submatrix_determinant_sum n
        (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y)) * density_matrix_from_vectors (eval_value_polynomials C.toPair y) (S'ᴴ * S') *
          complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y))) := by
      rw [div_lt_iff₀ (norm_sq_eq_4 y hyS)]
      linarith
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin C.R) (Fin C.R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h_trace_lt_n : ∀ᶠ t in 𝓝 (0 : ℝ),
        (Matrix.of (H y) * density_matrix_from_vectors (eval_field_polynomials C.toPair y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * density_matrix_from_vectors (eval_field_polynomials C.toPair y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (continuous_pair_map.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using h_c_exists_2)
    have h_exp_bound_6 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) / squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair y) < normalized_submatrix_determinant_sum n
        (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y)) * density_matrix_from_vectors (eval_value_polynomials C.toPair y) (S'ᴴ * S' + t • 1) *
          complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y))) := by
      have : Continuous fun t : ℝ => normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y)) *
          density_matrix_from_vectors (eval_value_polynomials C.toPair y) (S'ᴴ * S' + t • 1) * complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair y))) :=
        continuous_some_map.comp ((continuous_const.matrix_mul
          (continuous_pair_map.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using h_exp_bound_4)
    have aeval_height_bound_height_valuation_bounds : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (h_trace_lt_n.and h_exp_bound_6)
    obtain ⟨t, ⟨t_exists_2, second_pair_component⟩, ht⟩ := (aeval_height_bound_height_valuation_bounds.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, h_hermitian_conj_mul.add (real_scalar_mul_hermitian Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩,
      t_exists_2, second_pair_component⟩
    have := quadratic_form_conjTranspose_eq_norm_sq S' x
    unfold product_upper_set at this
    have hx : 0 ≤ squared_norm_sum_main_multivariable_approximation (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = squared_norm_sum_main_multivariable_approximation x := by
      simp only [squared_norm_sum_main_multivariable_approximation, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have trace_bound_condition : ∀ y ∈ S, ∀ h, pair_positive_definite_trace_bound C.toPair H φ y h → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      pair_positive_definite_trace_bound C.toPair H φ (a • y) h := by
    rintro y ⟨hy, hy1⟩ h ⟨h_mem_10, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨bilinear_form_action_on_basis, h_forall_k_j, hde⟩ := C.degrees
    have hsa : eval_field_polynomials C.toPair (a • y) = fun i => a ^ C.e • eval_field_polynomials C.toPair y i := by
      funext i l
      simp [eval_field_polynomials, homogeneous_poly_eval_smul_cone_bound_implication_chain (bilinear_form_action_on_basis i l) a y, smul_eq_mul]
    have hwa : eval_value_polynomials C.toPair (a • y) = fun i => a ^ (C.e + C.k) • eval_value_polynomials C.toPair y i := by
      funext i l
      simp [eval_value_polynomials, homogeneous_poly_eval_smul_cone_bound_implication_chain (h_forall_k_j i l) a y, smul_eq_mul]
    have hua : eval_euler_polynomials C.toPair (a • y) = a ^ (C.k + 1) • eval_euler_polynomials C.toPair y := by
      funext l
      simp [eval_euler_polynomials, homogeneous_poly_eval_smul_cone_bound_implication_chain (hde l) a y, smul_eq_mul]
    have hae : ∀ m : ℕ, ‖a ^ m‖ = 1 := fun m => by rw [norm_pow, ha, one_pow]
    have h_analytic_on_nhd_2 : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine hermitian_matrix_determined_by_quadratic_form_sesquilinear_form_identities (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((corollary_Q y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, hermitian_form_scalar_mul, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨h_mem_10, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * density_matrix_from_vectors (eval_field_polynomials C.toPair (a • y)) h).trace.re < n
      rw [h_analytic_on_nhd_2, hsa, bilinear_form_unit_scalar_invariance _ _ (hae _)]
      exact hΦ
    · show Real.exp (-φ (a • y)) / squared_norm_sum_main_multivariable_approximation (eval_euler_polynomials C.toPair (a • y)) < normalized_submatrix_determinant_sum n
        (complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair (a • y))) * density_matrix_from_vectors (eval_value_polynomials C.toPair (a • y)) h *
          complement_matrix_density_matrix_constructions (normalize_vector (eval_euler_polynomials C.toPair (a • y))))
      rw [hφa, hua, normalize_commutes_unit_scalar _ (hae _), sesquilinear_form_unit_scalar_invariance _ (hae _), norm_sq_smul_norm_sq_properties_and_scaling, hae, one_pow, one_mul, hwa,
        bilinear_form_unit_scalar_invariance _ _ (hae _)]
      exact hΓ
  obtain ⟨hc, imag_lower_bound⟩ := polynomial_hermitian_selection_theorem h_compact (fun y hy => hy.2) _ hconv hopen kernel_nonzero trace_bound_condition
  refine ⟨hc, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨h_hermitian_conj_mul, ⟨m, hm, h_mem_10⟩, hΦ, h_last_component_15⟩ := imag_lower_bound y hyS
  refine ⟨hermitian_lower_bound_implies_posdef h_hermitian_conj_mul hm h_mem_10, fun c _ hξ => ⟨?_, ?_⟩⟩
  · have neg_varpi_le_xi : ∀ ξ : complex_vector_main_multivariable_approximation C.P, ξ ⬝ᵥ normalize_vector (eval_euler_polynomials C.toPair y) = 0 →
        squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ ∑ i, c j i • eval_value_polynomials C.toPair y i) =
          product_upper_set (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ eval_value_polynomials C.toPair y i := fun ξ xi_ne_zero => by
      have := hξ ξ (h_compose_elim y hyS ξ xi_ne_zero)
      simp only [h_s_c_ne_zero] at this
      exact this
    rw [group_convolution_form y hy _ c hyS h_hermitian_conj_mul neg_varpi_le_xi]
    exact hΦ.le
  · have neg_varpi_le_xi : ∀ ξ : complex_vector_main_multivariable_approximation C.P, ξ ⬝ᵥ normalize_vector (eval_euler_polynomials C.toPair y) = 0 →
        squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ ∑ i, c j i • eval_value_polynomials C.toPair y i) =
          product_upper_set (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ eval_value_polynomials C.toPair y i := fun ξ xi_ne_zero => by
      have := hξ ξ (h_compose_elim y hyS ξ xi_ne_zero)
      simp only [h_s_c_ne_zero] at this
      exact this
    rw [hΓ y hyS _ c h_hermitian_conj_mul neg_varpi_le_xi]
    rw [div_lt_iff₀ (norm_sq_eq_4 y hyS)] at h_last_component_15
    linarith

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
