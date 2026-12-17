import Mathlib
import Proofs.analytic_matrix_cocycle

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma differentiable_constant_matrix {m n : Type} (M : Matrix m n ℝ) (s : Set ℂ) : matrix_analytic_on ℝ (fun _ => M) s :=
  fun _ _ _ _ => analyticAt_const

private lemma fderiv_const_x {m n : Type} (M : Matrix m n ℝ) (z v : ℂ) : matrix_fderiv ℝ (fun _ => M) z v = 0 := by
  ext i j
  simp [matrix_fderiv]

private lemma frechet_deriv_neg_argument {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    matrix_fderiv ℝ f z (-v) = -matrix_fderiv ℝ f z v := by
  ext i j
  simp [matrix_fderiv]

private lemma frechet_deriv_neg_function {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    matrix_fderiv ℝ (fun y => -f y) z v = -matrix_fderiv ℝ f z v := by
  ext i j
  simp [matrix_fderiv, Matrix.neg_apply, fderiv_fun_neg]

private lemma frechet_deriv_trace_eq_trace_frechet_deriv {p : Type} [Fintype p] {M : ℂ → Matrix p p ℝ} {z : ℂ} (h : matrix_analytic_on ℝ M {z}) (v : ℂ) :
    fderiv ℝ (fun y => (M y).trace) z v = (matrix_fderiv ℝ M z v).trace := by
  have hd : ∀ i ∈ (Finset.univ : Finset p), DifferentiableAt ℝ (fun y => M y i i) z :=
    fun i _ => (h i i z (Set.mem_singleton z)).differentiableAt
  simp only [Matrix.trace, Matrix.diag]
  rw [fderiv_fun_sum (A := fun i y => M y i i) hd]
  simp [matrix_fderiv]

private lemma pos_def_congruence {p r : Type} [Fintype p] [Fintype r] {H : Matrix p p ℝ} (B : Matrix p r ℝ) (hH : H.PosDef)
    (hB : Function.Injective B.mulVec) : (Bᵀ * H * B).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hB

private lemma frechet_deriv_congruence {p r : Type} [Fintype p] (extension_defect : subfield_containment_prop) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : matrix_analytic_on ℝ H {z}) : matrix_analytic_on ℝ (fun y => Bᵀ * H y * B) {z} ∧
      ∀ v, matrix_fderiv ℝ (fun y => Bᵀ * H y * B) z v = Bᵀ * matrix_fderiv ℝ H z v * B := by
  obtain ⟨h1, -, -⟩ := extension_defect ℝ ℂ {z}
  obtain ⟨a1, d1⟩ := h1 r p p (fun _ => Bᵀ) H (differentiable_constant_matrix _ _) hH
  obtain ⟨a2, d2⟩ := h1 r p r (fun y => Bᵀ * H y) (fun _ => B) a1 (differentiable_constant_matrix _ _)
  refine ⟨a2, fun v => ?_⟩
  rw [d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v, fderiv_const_x, fderiv_const_x]
  simp

private lemma frechet_deriv_pseudo_inverse {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (extension_defect : subfield_containment_prop) (threshold_bound_indexing_construction : derivation_integrality) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : matrix_analytic_on ℝ H {z}) (det_bound_divisibility : (Bᵀ * H z * B).det ≠ 0) :
    matrix_analytic_on ℝ (fun y => proj_comp_distrib (H y) B) {z} ∧ ∀ v, matrix_fderiv ℝ (fun y => proj_comp_distrib (H y) B) z v =
      B * (Bᵀ * H z * B)⁻¹ * Bᵀ * matrix_fderiv ℝ H z v * (1 - proj_comp_distrib (H z) B) := by
  obtain ⟨h1, -, h3⟩ := extension_defect ℝ ℂ {z}
  obtain ⟨aG, polynomial_evaluation_pairing⟩ := frechet_deriv_congruence extension_defect B hH
  have h_analytic_inverse : matrix_analytic_on ℝ (fun y => (Bᵀ * H y * B)⁻¹) {z} :=
    (h3 r _ aG).2.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact det_bound_divisibility
  obtain ⟨a1, d1⟩ := h1 p r r (fun _ => B) _ (differentiable_constant_matrix _ _) h_analytic_inverse
  obtain ⟨a2, d2⟩ := h1 p r p _ (fun _ => Bᵀ) a1 (differentiable_constant_matrix _ _)
  obtain ⟨a3, d3⟩ := h1 p p p _ H a2 hH
  refine ⟨a3, fun v => ?_⟩
  have threshold_bound_result := (threshold_bound_indexing_construction ℝ ℂ r (fun y => Bᵀ * H y * B) z v aG det_bound_divisibility).1
  show matrix_fderiv ℝ (fun y => B * (Bᵀ * H y * B)⁻¹ * Bᵀ * H y) z v = _
  rw [d3 z (Set.mem_singleton z) v, d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v,
    fderiv_const_x, fderiv_const_x, threshold_bound_result, polynomial_evaluation_pairing]
  simp only [proj_comp_distrib, Matrix.mul_sub, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma frechet_deriv_projected_pinv_trace {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (extension_defect : subfield_containment_prop) (threshold_bound_indexing_construction : derivation_integrality) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : matrix_analytic_on ℝ H {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, matrix_fderiv ℝ H z w = H z * matrix_fderiv ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => log_det_of_gram_matrix (H u) B) z w = (proj_comp_distrib (H z) B * matrix_fderiv ℝ K z (I * w)).trace := by
  obtain ⟨-, -, h3⟩ := extension_defect ℝ ℂ {z}
  obtain ⟨aG, polynomial_evaluation_pairing⟩ := frechet_deriv_congruence extension_defect B hH
  have finrank_pos_5 := (pos_def_congruence B hpos hB).det_pos
  have hdiff : DifferentiableAt ℝ (fun y => (Bᵀ * H y * B).det) z :=
    ((h3 r _ aG).1 z (Set.mem_singleton z)).differentiableAt
  have nonvanishing_log_representation := (hdiff.hasFDerivAt.log finrank_pos_5.ne').fderiv
  simp only [log_det_of_gram_matrix]
  rw [nonvanishing_log_representation, FunLike.coe_smul, Pi.smul_apply, (threshold_bound_indexing_construction ℝ ℂ r _ z w aG finrank_pos_5.ne').2, polynomial_evaluation_pairing, hHK, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ finrank_pos_5.ne', one_mul]
  set A := matrix_fderiv ℝ K z (I * w)
  rw [show (Bᵀ * H z * B)⁻¹ * (Bᵀ * (H z * A) * B) = ((Bᵀ * H z * B)⁻¹ * Bᵀ * H z * A) * B by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [proj_comp_distrib, Matrix.mul_assoc]

private lemma frechet_deriv_pinv_trace_product {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (extension_defect : subfield_containment_prop) (threshold_bound_indexing_construction : derivation_integrality) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : matrix_analytic_on ℝ H {z}) (hK : matrix_analytic_on ℝ K {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, matrix_fderiv ℝ H z w = H z * matrix_fderiv ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => (proj_comp_distrib (H u) B * matrix_fderiv ℝ K u (I * w)).trace) z w =
      (proj_comp_distrib (H z) B * matrix_fderiv ℝ K z (I * w) * (1 - proj_comp_distrib (H z) B) * matrix_fderiv ℝ K z (I * w)).trace +
      (proj_comp_distrib (H z) B * matrix_fderiv ℝ (fun u => matrix_fderiv ℝ K u (I * w)) z w).trace := by
  obtain ⟨h1, h2, -⟩ := extension_defect ℝ ℂ {z}
  have det_bound_divisibility := (pos_def_congruence B hpos hB).det_pos.ne'
  obtain ⟨coefficient_with_base, vec_val_pair⟩ := frechet_deriv_pseudo_inverse extension_defect threshold_bound_indexing_construction B hH det_bound_divisibility
  have A_monotone_in_k_bounded_matrix_rational_approximation := (h2 p p K hK (I * w)).1
  obtain ⟨rescaled_y_flow, h_rescaled⟩ := h1 p p p _ _ coefficient_with_base A_monotone_in_k_bounded_matrix_rational_approximation
  rw [frechet_deriv_trace_eq_trace_frechet_deriv rescaled_y_flow, h_rescaled z (Set.mem_singleton z), vec_val_pair, hHK, Matrix.trace_add]
  congr 1
  simp only [proj_comp_distrib, Matrix.mul_assoc]

private lemma frechet_deriv_posdef_is_symm {p : Type} {H : ℂ → Matrix p p ℝ} {z : ℂ} (h : ∀ᶠ u in 𝓝 z, (H u).PosDef) (v : ℂ) :
    (matrix_fderiv ℝ H z v).IsSymm := by
  have hs : ∀ i j, (fun y => H y j i) =ᶠ[𝓝 z] fun y => H y i j := fun i j =>
    h.mono fun u hu => by simpa using hu.isHermitian.apply i j
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [matrix_fderiv, Matrix.of_apply]
  rw [(hs i j).fderiv_eq]

theorem main_result_transcendence_symmetric_matrix_foundation : main_result_transcendence := by
  intro extension_defect threshold_bound_indexing_construction threshold_bound_2 p r _ _ _ _ H K B u0 hH hK aeval_homogeneous_scaling_independence_valuation hB
  have eval_general : ∀ {F : ℂ → Matrix p p ℝ}, matrix_analytic_on ℝ F {u0} → ∀ᶠ u in 𝓝 u0, matrix_analytic_on ℝ F {u} := by
    intro F hF
    have h : ∀ i j, ∀ᶠ u in 𝓝 u0, AnalyticAt ℝ (fun x => F x i j) u := fun i j =>
      (hF i j u0 (Set.mem_singleton u0)).eventually_analyticAt
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with u hu
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hu i j
  have eval_diophantine_fn := (eval_general hH).and aeval_homogeneous_scaling_independence_valuation
  have hφ : ∀ w, (fun u => fderiv ℝ (fun u => log_det_of_gram_matrix (H u) B) u w) =ᶠ[𝓝 u0]
      fun u => (proj_comp_distrib (H u) B * matrix_fderiv ℝ K u (I * w)).trace := fun w =>
    eval_diophantine_fn.mono fun u hu => frechet_deriv_projected_pinv_trace extension_defect threshold_bound_indexing_construction B hu.1 hu.2.1 hu.2.2 hB w
  have h_pos_def_4 : (H u0).PosDef := aeval_homogeneous_scaling_independence_valuation.self_of_nhds.1
  have self_nhds_mem := aeval_homogeneous_scaling_independence_valuation.self_of_nhds.2
  have cone_witt_cond : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun u => log_det_of_gram_matrix (H u) B) z w) u0 w =
      (proj_comp_distrib (H u0) B * matrix_fderiv ℝ K u0 (I * w) * (1 - proj_comp_distrib (H u0) B) * matrix_fderiv ℝ K u0 (I * w)).trace +
      (proj_comp_distrib (H u0) B * matrix_fderiv ℝ (fun u => matrix_fderiv ℝ K u (I * w)) u0 w).trace := fun w => by
    rw [(hφ w).fderiv_eq, frechet_deriv_pinv_trace_product extension_defect threshold_bound_indexing_construction B hH hK h_pos_def_4 self_nhds_mem hB w]
  have bilinear_sum_eq : matrix_fderiv ℝ (fun u => matrix_fderiv ℝ K u (I * I)) u0 I = -matrix_fderiv ℝ (fun u => matrix_fderiv ℝ K u (I * 1)) u0 1 := by
    have h2 := ((extension_defect ℝ ℂ {u0}).2.1 p p K hK I).2 u0 (Set.mem_singleton u0) 1
    simp only [Complex.I_mul_I, mul_one, frechet_deriv_neg_argument]
    rw [frechet_deriv_neg_function, h2]
  have hsym : ∀ w, (H u0 * matrix_fderiv ℝ K u0 (I * w)).IsSymm := fun w => by
    rw [← self_nhds_mem w]
    exact frechet_deriv_posdef_is_symm (aeval_homogeneous_scaling_independence_valuation.mono fun u hu => hu.1) w
  obtain ⟨log_height_nonneg_5, -⟩ := threshold_bound_2 p r (H u0) _ B h_pos_def_4 (hsym 1) hB
  obtain ⟨h_z_nonneg, morphism_evaluation_at_points⟩ := threshold_bound_2 p r (H u0) _ B h_pos_def_4 (hsym I) hB
  have hessian_zero : real_laplacian_complex (fun u => log_det_of_gram_matrix (H u) B) u0 =
      (proj_comp_distrib (H u0) B * matrix_fderiv ℝ K u0 (I * 1) * (1 - proj_comp_distrib (H u0) B) * matrix_fderiv ℝ K u0 (I * 1)).trace +
      (proj_comp_distrib (H u0) B * matrix_fderiv ℝ K u0 (I * I) * (1 - proj_comp_distrib (H u0) B) * matrix_fderiv ℝ K u0 (I * I)).trace := by
    simp only [real_laplacian_complex]
    rw [cone_witt_cond 1, cone_witt_cond I, bilinear_sum_eq, Matrix.mul_neg, Matrix.trace_neg]
    ring
  refine ⟨hessian_zero ▸ add_nonneg log_height_nonneg_5 h_z_nonneg, fun h0 => ?_⟩
  rw [hessian_zero] at h0
  obtain ⟨C, hC⟩ := morphism_evaluation_at_points (by linarith)
  refine ⟨-C, ?_⟩
  rw [Complex.I_mul_I, frechet_deriv_neg_argument, Matrix.neg_mul] at hC
  rw [Matrix.mul_neg, ← hC, neg_neg]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
