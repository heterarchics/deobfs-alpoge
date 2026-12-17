import Proofs.cone_bound_implication_chain
import Proofs.cone_norm_monotonicity
import Proofs.potential_schur_bound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.scalar_invariance_and_analytic_bounds

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.cone_norm_monotonicity

variable {N n : ℕ}

private lemma homogeneous_poly_eval_smul_cone_bound_implication_chain {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (a : ℂ)
    (y : complex_vector_main_multivariable_approximation N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : ∑ i ∈ m.support, m i = d := (hp.degree_eq_sum_deg_support hm).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

private lemma norm_sq_smul_norm_sq_properties_and_scaling (a : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (a • y) = ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma gram_det_smul {k : ℕ} (l : Fin k → ℂ) (B : Fin k → complex_vector_main_multivariable_approximation N) :
    gram_matrix_of_function (fun i => l i • B i) = (∏ i, ‖l i‖ ^ 2) * gram_matrix_of_function B := by
  have hM : (Matrix.of fun a b => star (l a • B a) ⬝ᵥ (l b • B b)) =
      Matrix.diagonal (fun a => star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b) * Matrix.diagonal l := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  unfold gram_matrix_of_function
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have h : (∏ a, star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det * ∏ a, l a =
      ((∏ i, ‖l i‖ ^ 2 : ℝ) : ℂ) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    rw [mul_comm _ (∏ a, l a), ← mul_assoc, ← Finset.prod_mul_distrib]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.star_def]
    exact Complex.mul_conj' _
  rw [h, Complex.re_ofReal_mul]

theorem pair_monotonicity_in_T {C : Pair N n} {T T' : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (h : C.orthonormal_frame_condition T X c L) (hT : T ≤ T') : C.orthonormal_frame_condition T' X c L :=
  ⟨h.1, monotonicity_in_T h.2.1 hT, monotonicity_in_T h.2.2.1 hT, monotonicity_in_T h.2.2.2 hT⟩

theorem componentwise_bounded_family {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {b : ℂ → ι → E} (hb : analytic_bounded_on_unit_ball T b) (i : ι) :
    analytic_bounded_on_unit_ball T (fun z => b z i) := by
  have main_hypothesis_chain_two_unconditional : AnalyticOnNhd ℂ (fun z => b z i) (closedBall 0 1) := fun z hz => analyticAt_pi_iff.1 (hb.1 z hz) i
  refine ⟨main_hypothesis_chain_two_unconditional, fun z hz => (norm_le_pi_norm (b z) i).trans (hb.2.1 z hz), ?_⟩
  have existence_special_eigenvector : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv (fun z => b z i) w‖ ^ 2 ≤ ‖deriv b w‖ ^ 2 := fun w hw => by
    have hw' := ball_subset_closedBall hw
    have homogeneous_poly_deriv_at_zero : deriv (fun z => b z i) w = deriv b w i :=
      (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) i).symm
    rw [homogeneous_poly_deriv_at_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
  have hi1 : IntegrableOn (fun w => ‖deriv (fun z => b z i) w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((main_hypothesis_chain_two_unconditional.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have norm_inv_two_i_complex_le_one : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  exact (setIntegral_mono_on hi1 norm_inv_two_i_complex_le_one measurableSet_ball existence_special_eigenvector).trans hb.2.2

theorem analytic_composition_polynomial_eval {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) {s : Set ℂ}
    {X : ℂ → complex_vector_main_multivariable_approximation N} {w : ℂ → complex_vector_main_multivariable_approximation R} (hX : AnalyticOnNhd ℂ X s) (hw : AnalyticOnNhd ℂ w s) :
    AnalyticOnNhd ℂ (fun z => eval_polynomial_family σ (X z) (w z)) s := by
  intro z hz
  refine analyticAt_pi_iff.2 fun l => ?_
  simp only [eval_polynomial_family]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hp := AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (A := ℂ) (B := ℂ) (f := X) (z := z)
    (fun j => analyticAt_pi_iff.1 (hX z hz) j) (σ i l)
  exact (analyticAt_pi_iff.1 (hw z hz) i).mul (by simpa only [MvPolynomial.aeval_eq_eval] using hp)

theorem deriv_scalar_mul_at_zero {w : ℂ → complex_vector_main_multivariable_approximation N} (hw : DifferentiableAt ℂ w 0) :
    deriv (fun z => z • w z) 0 = w 0 := by
  have h : HasDerivAt (fun z => z • w z) ((0 : ℂ) • deriv w 0 + (1 : ℂ) • w 0) 0 :=
    (hasDerivAt_id' 0).smul hw.hasDerivAt
  rw [h.deriv, zero_smul, one_smul, zero_add]

theorem pair_condition_scalar_invariant {C : Pair N n} {x : complex_vector_main_multivariable_approximation N} {v : ℝ} (h : C.from_rows_cols_matrix_identities x v) {a : ℂ} (ha : a ≠ 0) :
    C.from_rows_cols_matrix_identities (a • x) v := by
  intro c
  obtain ⟨hf, fatou_component, h_u_distinct⟩ := C.degrees
  set d : Fin n → complex_vector_main_multivariable_approximation C.R := fun j => a ^ C.e • c j with hd
  have h_linear_map_3 : ∀ {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) (w : complex_vector_main_multivariable_approximation R) (t : ℂ),
      eval_polynomial_family σ y (t • w) = t • eval_polynomial_family σ y w := by
    intro R P σ y w t
    funext l
    simp only [eval_polynomial_family, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have subfield_membership_2 : ∀ w : complex_vector_main_multivariable_approximation C.R, eval_polynomial_family C.field (a • x) w = a ^ C.e • eval_polynomial_family C.field x w := by
    intro w
    funext l
    simp only [eval_polynomial_family, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [homogeneous_poly_eval_smul_cone_bound_implication_chain (hf i l)]
    ring
  have complex_sign_to_zmod2 : ∀ w : complex_vector_main_multivariable_approximation C.R, eval_polynomial_family C.value (a • x) w = a ^ (C.e + C.k) • eval_polynomial_family C.value x w := by
    intro w
    funext l
    simp only [eval_polynomial_family, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [homogeneous_poly_eval_smul_cone_bound_implication_chain (fatou_component i l)]
    ring
  have hV : C.weierstrass_triple (a • x) c =
      fun i => (Fin.cons (a ^ (C.k + 1)) (fun _ => a ^ C.k) : Fin (n + 1) → ℂ) i • C.weierstrass_triple x d i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext l
      simp only [Pair.weierstrass_triple, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      exact homogeneous_poly_eval_smul_cone_bound_implication_chain (h_u_distinct l) a x
    · simp only [Pair.weierstrass_triple, Fin.cons_succ, complex_sign_to_zmod2, hd, h_linear_map_3, smul_smul, pow_add]
      ring_nf
  have hF : (Fin.cons (a • x) (fun j => eval_polynomial_family C.field (a • x) (c j)) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) =
      fun i => (Fin.cons a (fun _ => 1) : Fin (n + 1) → ℂ) i •
        (Fin.cons x (fun j => eval_polynomial_family C.field x (d j)) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [subfield_membership_2, hd, h_linear_map_3]
  rw [hV, gram_det_smul, hF, gram_det_smul, norm_sq_smul_norm_sq_properties_and_scaling]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow, Finset.prod_const_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow, mul_one]
  have h1 := h d
  have hP : 0 ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n := by positivity
  calc (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * gram_matrix_of_function (C.weierstrass_triple x d)
      ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * (Real.exp v * squared_norm_sum_main_multivariable_approximation x ^ ((n + 1) * C.k) *
          gram_matrix_of_function (Fin.cons x fun j => eval_polynomial_family C.field x (d j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = _ := by ring

private lemma squared_norm_continuous_on_complex_vectors : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma hermitian_form_scalar_mul {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : complex_vector_main_multivariable_approximation k) :
    product_upper_set H (c • V) = ‖c‖ ^ 2 * product_upper_set H V := by
  unfold product_upper_set
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma continuous_matrix_vector_map {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × complex_vector_main_multivariable_approximation k => product_upper_set (Matrix.of p.1) p.2 := by
  unfold product_upper_set
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

private lemma potential_difference_linearity (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (y V : complex_vector_main_multivariable_approximation N) :
    C.submodule_x δ φ y V - C.submodule_x 0 φ y V = δ * (product_upper_set (Matrix.of (C.gauss_sum_quadratic y)) V + normalized_schur_complement y V) := by
  unfold kahler_pair.submodule_x
  ring

private lemma hermitian_form_continuous (height_with_unity_prepended : differential_operator_axiom_holds) (C : kahler_pair N n) (δ : ℝ) {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set) :
    ContinuousOn (fun z => C.submodule_x δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, h_continuous_on, h_elimination_bound⟩ := (height_with_unity_prepended N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := h_continuous_on.comp hX.continuousOn hXC
  refine (continuous_matrix_vector_map.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((h_elimination_bound (X z) (hXC z hz)).2 (deriv X z))

private lemma integrable_log_weighted_derivative (height_with_unity_prepended : differential_operator_axiom_holds) (h_intro_var_37 : circle_average_identities) (C : kahler_pair N n) (δ : ℝ)
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.submodule_x δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := hermitian_form_continuous height_with_unity_prepended C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (potential_log_integral.log_norm_integrable_on_unit_ball_potential_log_integral h_intro_var_37).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem scalar_multiple_invariance (height_with_unity_prepended : differential_operator_axiom_holds) (h_weight_bound_6 : weight_bound_properties) (h_regularization : cone_regularization_property) (h_intro_30 : regularity_conditions) (C : kahler_pair N n)
    {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {Y : ℂ → complex_vector_main_multivariable_approximation N} {e : ℂ → ℂ}
    (hY : AnalyticOnNhd ℂ Y (closedBall 0 1)) (he : AnalyticOnNhd ℂ e (closedBall 0 1))
    (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0) (h_second : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.cone_set)
    (h_diag_nonneg : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.nondegenerate_locus) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.valid_params_structure x (fun z => e z • Y z)) ∧
    C.weighted_log_integral δ φ (fun z => e z • Y z) = C.weighted_log_integral δ φ Y ∧
    normalized_schur_complement (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = normalized_schur_complement (Y 0) (deriv Y 0) := by
  have morphism_evaluation_at_points : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.cone_set := fun z hz =>
    (((h_regularization N n C.toCone).2.2 (Y z) (h_second z hz)).1 (e z) (he0 z hz)).1
  have h_char_eval : ∀ z ∈ ball (0 : ℂ) 1, e z • Y z ∈ C.nondegenerate_locus := fun z hz =>
    ((h_intro_30 N n C.toPair (Y z) (h_second z (ball_subset_closedBall hz))).2.2.1 (h_diag_nonneg z hz)).1 (e z)
      (he0 z (ball_subset_closedBall hz))
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (morphism_evaluation_at_points z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      h_char_eval⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv (fun z => e z • Y z) z) / squared_norm_sum_main_multivariable_approximation (e z • Y z)) (closedBall 0 1) :=
      (squared_norm_continuous_on_complex_vectors.comp_continuousOn morphism_evaluation_at_points.deriv.continuousOn).div
        (squared_norm_continuous_on_complex_vectors.comp_continuousOn morphism_evaluation_at_points.continuousOn) fun z hz => (norm_pos_on_sphere (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (height_with_unity_prepended N n C δ φ hφ).2.1
    unfold kahler_pair.weighted_log_integral
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (h_second z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((h_weight_bound_6 N 0).2 (Y 0) (h_second 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

theorem circle_average_bound_scalar_invariance_and_analytic_bounds (height_with_unity_prepended : differential_operator_axiom_holds) (C : kahler_pair N n) {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {X : ℂ → complex_vector_main_multivariable_approximation N} {b : ℂ → Fin n → complex_vector_main_multivariable_approximation N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.submodule_x δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.submodule_x δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, h_continuous_on, hH⟩ := (height_with_unity_prepended N n C δ φ hφ).1
  have h_sphere_subset : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.submodule_x δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have h_analytic_at_4 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have h_continuous_on_7 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := h_continuous_on.comp h_analytic_at_4 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (continuous_matrix_vector_map (k := N)).comp_continuousOn (h_continuous_on_7.prodMk hV)
    refine (hQ.mono h_sphere_subset).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (h_sphere_subset hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.submodule_x δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have coordinate_satisfies_H : ‖z‖ = 1 := by simpa using hz
    have h_xc_apply := hXC z (h_sphere_subset hz)
    calc ∑ j, C.submodule_x δ φ (X z) (z • b z j) = ∑ j, C.submodule_x δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) h_xc_apply).2, (hH (X z) h_xc_apply).2, hermitian_form_scalar_mul, coordinate_satisfies_H, one_pow, one_mul]
      _ ≤ n := hs z hz

theorem potential_monotone_in_delta (height_with_unity_prepended : differential_operator_axiom_holds) (h_weight_bound_6 : weight_bound_properties) (h_intro_var_37 : circle_average_identities) (C : kahler_pair N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {X : ℂ → complex_vector_main_multivariable_approximation N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set) :
    C.weighted_log_integral 0 φ X ≤ C.weighted_log_integral δ φ X := by
  unfold kahler_pair.weighted_log_integral
  refine setIntegral_mono_on (integrable_log_weighted_derivative height_with_unity_prepended h_intro_var_37 C 0 hφ hX hXC)
    (integrable_log_weighted_derivative height_with_unity_prepended h_intro_var_37 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have nonvanishing_log_representation : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ product_upper_set (Matrix.of (C.gauss_sum_quadratic (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.valuation_membership_property_perturbed_var_map_bounds.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ normalized_schur_complement (X z) (deriv X z) := (((h_weight_bound_6 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := potential_difference_linearity C δ φ (X z) (deriv X z)
  have h2 : C.submodule_x 0 φ (X z) (deriv X z) ≤ C.submodule_x δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem schur_convexity_bound (height_with_unity_prepended : differential_operator_axiom_holds) (C : kahler_pair N n) {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ)
    {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, C.polynomial_basis_property (X z) (c z))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1 ∧ Real.exp (-φ (X z)) ≤ gram_matrix_of_function (C.weierstrass_triple (X z) (c z))) :
    -Real.log (gram_matrix_of_function (C.weierstrass_triple (X 0) (c 0))) + (n + 1) * (C.k + 1) * Real.log (squared_norm_sum_main_multivariable_approximation (X 0)) ≤
      φ (X 0) + C.weighted_log_integral 0 φ X := by
  have hchar := (height_with_unity_prepended N n C 0 φ hφ).2.2.2 X c hX hc hB
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|, 0 ≤ C.weighted_log_potential 0 φ (X z) (c z) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < gram_matrix_of_function (C.weierstrass_triple (X z) (c z)) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (gram_matrix_of_function (C.weierstrass_triple (X z) (c z))) := (Real.le_log_iff_exp_le hg).2 h2
    simp only [Pair.weighted_log_potential, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [Pair.weighted_log_potential, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.scalar_invariance_and_analytic_bounds
