import Proofs.cone_bound_implication_chain
import Proofs.circle_average_jensen

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_jensen_2.circle_average_jensen

private theorem cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem squared_norm_continuous_on_complex_vectors {ι : Type} [Fintype ι] : Continuous fun v : ι → ℂ => squared_norm_sum_main_multivariable_approximation v := by
  unfold squared_norm_sum_main_multivariable_approximation; fun_prop

private theorem sum_transpose_symplectic_identity_continuity {N k : ℕ} : Continuous fun B : Fin k → complex_vector_main_multivariable_approximation N => gram_matrix_of_function B := by
  unfold gram_matrix_of_function
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private theorem norm_sq_smooth {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (fun y : ι → ℂ => squared_norm_sum_main_multivariable_approximation y) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem norm_pos_on_sphere {ι : Type} [Fintype ι] {y : ι → ℂ} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : y i ≠ 0 := by simpa using hi
  unfold squared_norm_sum_main_multivariable_approximation
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi') 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem analytic_componentwise {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ι → E} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ι) : AnalyticAt ℂ (fun w => f w i) z :=
  analyticAt_pi_iff.1 hf i

private theorem analytic_at_mv_poly_eval {N : ℕ} {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (Q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun w => MvPolynomial.eval (X w) Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (analytic_componentwise hX i)

private theorem analytic_matrix_minor {N k : ℕ} {B : ℂ → Fin k → complex_vector_main_multivariable_approximation N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (α : Fin k → Fin N) : AnalyticAt ℂ (fun w => reindexed_matrix_det (B w) α) z := by
  have h : (fun w => reindexed_matrix_det (B w) α) =
      fun w => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * ∏ i, B w (σ i) (α i) := by
    funext w
    simp [reindexed_matrix_det, Matrix.det_apply']
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact analytic_componentwise (analytic_componentwise hB (σ i)) (α i)

private theorem analytic_at_pair_apply {N n : ℕ} (C : Pair N n) {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R}
    {z : ℂ} (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun w => C.weierstrass_triple (X w) (c w)) z := by
  refine AnalyticAt.pi fun b => ?_
  cases b using Fin.cases with
  | zero =>
    simp only [Pair.weierstrass_triple, Fin.cons_zero]
    exact AnalyticAt.pi fun a => analytic_at_mv_poly_eval hX _
  | succ j =>
    simp only [Pair.weierstrass_triple, Fin.cons_succ]
    exact AnalyticAt.pi fun l => Finset.analyticAt_fun_sum _ fun i _ =>
      (analytic_componentwise (analytic_componentwise hc j) i).mul (analytic_at_mv_poly_eval hX _)

private theorem log_norm_subharmonic_inequality (hL : second_derivative_axioms) (hD : circle_average_identities) (hG : weight_bound_properties) {N : ℕ}
    {w : ℂ → complex_vector_main_multivariable_approximation N} (hw : AnalyticOnNhd ℂ w (closedBall 0 1)) (kernel_nonzero : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0) :
    Real.log (squared_norm_sum_main_multivariable_approximation (w 0)) ≤ Real.circleAverage (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) 0 1 := by
  have hf : ∀ y : complex_vector_main_multivariable_approximation N, y ≠ 0 → ContDiffAt ℝ 2 (fun y : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation y)) y := fun y hy =>
    (norm_sq_smooth.contDiffAt.of_le (by norm_cast)).log (norm_pos_on_sphere hy).ne'
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) z := fun z hz =>
    (hf (w z) (kernel_nonzero z hz)).comp z ((hw z hz).contDiffAt.restrict_scalars ℝ)
  have h_cont_diff_7 := hD.1 _ hu
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h_main_hypothesis_2 : complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) z 1 =
        complex_hessian_quadratic_form_main_multivariable_approximation (fun y : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation y)) (w z) (fderiv ℂ w z 1) :=
      hL.2.1 ℂ (complex_vector_main_multivariable_approximation N) (fun y => Real.log (squared_norm_sum_main_multivariable_approximation y)) w z 1 (hf (w z) (kernel_nonzero z hz')) (hw z hz')
    have schur_complement_nonneg := ((hG N 0).2 (w z) (kernel_nonzero z hz')).2 (fderiv ℂ w z 1)
    have nonvanishing_log_representation : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) (by simpa using (mem_ball_zero_iff.1 hz).le))
    rw [h_main_hypothesis_2, schur_complement_nonneg.1]
    exact mul_nonneg (mul_nonneg (by positivity) nonvanishing_log_representation) schur_complement_nonneg.2.1
  linarith

private theorem log_determinant_subharmonic_inequality (hL : second_derivative_axioms) (hD : circle_average_identities) (hG : weight_bound_properties) {N k : ℕ}
    {B : ℂ → Fin k → complex_vector_main_multivariable_approximation N} (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (kernel_nonzero : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (B z)) :
    Real.log (gram_matrix_of_function (B 0)) ≤ Real.circleAverage (fun z => Real.log (gram_matrix_of_function (B z))) 0 1 := by
  set eqv := Fintype.equivFin (Fin k → Fin N)
  set w : ℂ → complex_vector_main_multivariable_approximation (Fintype.card (Fin k → Fin N)) := fun z β => reindexed_matrix_det (B z) (eqv.symm β)
  have gram_det_result : ∀ z, (k.factorial : ℝ) * gram_matrix_of_function (B z) = squared_norm_sum_main_multivariable_approximation (w z) := fun z => by
    have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (w z) = squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det (B z)) := by
      unfold squared_norm_sum_main_multivariable_approximation
      exact Fintype.sum_equiv eqv.symm _ _ fun β => rfl
    rw [analytic_at_squared_norm]
    exact ((hG N k).1 (B z)).1
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < gram_matrix_of_function (B z) := fun z hz => ((hG N k).1 (B z)).2.1.2 (kernel_nonzero z hz)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hw : AnalyticOnNhd ℂ w (closedBall 0 1) := fun z hz =>
    AnalyticAt.pi fun β => analytic_matrix_minor (hB z hz) _
  have h_ne_zero_5 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < squared_norm_sum_main_multivariable_approximation (w z) := fun z hz => by
    rw [← gram_det_result z]
    exact mul_pos hfac (hpos z hz)
  have w_ne_zero : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0 := fun z hz h => by
    have h1 := h_ne_zero_5 z hz
    rw [h] at h1
    simp [squared_norm_sum_main_multivariable_approximation] at h1
  have nonvanishing_log_representation : ∀ z ∈ closedBall (0 : ℂ) 1,
      Real.log (gram_matrix_of_function (B z)) = Real.log (squared_norm_sum_main_multivariable_approximation (w z)) - Real.log k.factorial := fun z hz => by
    rw [← gram_det_result z, Real.log_mul hfac.ne' (hpos z hz).ne']
    ring
  have hcont : ContinuousOn (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) (sphere 0 1) := fun z hz =>
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    ((norm_sq_smooth.continuous.continuousAt.comp (hw z hz').continuousAt).log (h_ne_zero_5 z hz').ne').continuousWithinAt
  have key := log_norm_subharmonic_inequality hL hD hG hw w_ne_zero
  rw [nonvanishing_log_representation 0 (by simp), Real.circleAverage_congr_sphere (f₂ := fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z)) - Real.log k.factorial)
    (fun z hz => nonvanishing_log_representation z (sphere_subset_closedBall (by simpa using hz))),
    Real.circleAverage_fun_sub (hcont.circleIntegrable zero_le_one) (circleIntegrable_const _ _ _),
    Real.circleAverage_const]
  linarith

private theorem analytic_at_composed_sum {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) {X : ℂ → complex_vector_main_multivariable_approximation N}
    {B : ℂ → Fin k → complex_vector_main_multivariable_approximation P} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => swap_properties l (X w) (B w)) z := by
  unfold swap_properties
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ => ?_
  exact analyticAt_const.mul ((analytic_componentwise hX i).mul (analytic_matrix_minor hB α))

private theorem homogeneous_poly_eval_smul_cone_bound_implication_chain {N e : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : Q.IsHomogeneous e)
    (c : ℂ) (y : complex_vector_main_multivariable_approximation N) : MvPolynomial.eval (c • y) Q = c ^ e * MvPolynomial.eval y Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : e = ∑ i, d i := by
    rw [hQ.degree_eq_sum_deg_support hd]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← total_coeff_degree]
  ring

private theorem norm_sq_smul_norm_sq_properties_and_scaling {N : ℕ} (c : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • y) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem evaluation_normalization {M n : ℕ} {C : Pair (M + 1) n} {Z : implicit_function_data_main_multivariable_approximation n} (u : cone_comparison_data C Z) {p : complex_vector_main_multivariable_approximation n × ℂ}
    (hp : p ∈ Z.cone_set) : Z.ratio_def u.num 1 p 0 = 1 := by
  have h := hp.2
  simp only [implicit_function_data_main_multivariable_approximation.ratio_def, u.num_zero, ring_hom_from_pq]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ h)

private theorem cross_ratio_determinant_scales_by_matrix_det {N k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → complex_vector_main_multivariable_approximation N) (α : Fin k → Fin N) :
    reindexed_matrix_det (fun a => ∑ b, A a b • F b) α = A.det * reindexed_matrix_det F α := by
  unfold reindexed_matrix_det
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem weighted_bilinear_sum_scales_by_matrix_det {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (y : complex_vector_main_multivariable_approximation N)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → complex_vector_main_multivariable_approximation P) :
    swap_properties l y (fun a => ∑ b, A a b • F b) = A.det * swap_properties l y F := by
  simp only [swap_properties, cross_ratio_determinant_scales_by_matrix_det, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem bilinear_form_smul_linear {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (c : ℂ) (y : complex_vector_main_multivariable_approximation N)
    (F : Fin k → complex_vector_main_multivariable_approximation P) : swap_properties l (c • y) F = c * swap_properties l y F := by
  simp only [swap_properties, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem local_to_global_bound_transfer (hG : weight_bound_properties) (hPL : regularity_conditions) {M n : ℕ} {C : Pair (M + 1) n} {Z : implicit_function_data_main_multivariable_approximation n}
    (u : cone_comparison_data C Z) {centralizer_extension : ℝ}
    (hBc : ∀ p ∈ Z.cone_set, ∀ W, W = C.weierstrass_triple (Z.ratio_def u.num 1 p) (fun j => Z.ratio_def (u.lift j) 1 p) →
      squared_norm_sum_main_multivariable_approximation (Z.ratio_def u.num 1 p) * gram_matrix_of_function W ≤ centralizer_extension * (‖swap_properties u.coeff (Z.ratio_def u.num 1 p) W‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) ∧
      ‖swap_properties u.coeff (Z.ratio_def u.num 1 p) W‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ≤ centralizer_extension * (squared_norm_sum_main_multivariable_approximation (Z.ratio_def u.num 1 p) * gram_matrix_of_function W))
    {y : complex_vector_main_multivariable_approximation (M + 1)} {c : Fin n → complex_vector_main_multivariable_approximation C.R} (hy : C.polynomial_basis_property y c) {q : complex_vector_main_multivariable_approximation n × ℂ}
    (hq : q ∈ Z.cone_set) (fr_implies_property : y = y 0 • Z.ratio_def u.num 1 q) :
    squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function (C.weierstrass_triple y c) ≤ centralizer_extension * (‖swap_properties u.coeff y (C.weierstrass_triple y c)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)) ∧
      ‖swap_properties u.coeff y (C.weierstrass_triple y c)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1) ≤ centralizer_extension * (squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function (C.weierstrass_triple y c)) := by
  obtain ⟨hyp, -⟩ := hy
  set x := Z.ratio_def u.num 1 q with h_x_def
  set L : Fin n → complex_vector_main_multivariable_approximation C.R := fun j => Z.ratio_def (u.lift j) 1 q with hessian_def
  set F := C.weierstrass_triple x L with h_theta_zero_linear
  have hxb : C.polynomial_basis_property x L := (u.basis q hq).2
  have hl : y 0 ≠ 0 := fun h => hyp.1 (by rw [fr_implies_property, h, zero_smul])
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ {d : ℕ} {Q : MvPolynomial (Fin (M + 1)) ℂ}, Q.IsHomogeneous d →
      MvPolynomial.eval y Q = y 0 ^ d * MvPolynomial.eval x Q := fun hQ => by
    rw [show MvPolynomial.eval y _ = MvPolynomial.eval (y 0 • x) _ from congrArg (MvPolynomial.eval · _) fr_implies_property]
    exact homogeneous_poly_eval_smul_cone_bound_implication_chain hQ _ _
  have hF0 : F 0 = fun a => MvPolynomial.eval x (C.euler a) := by simp [h_theta_zero_linear, Pair.weierstrass_triple]
  have h_local_var : ∀ b, eval_polynomial_family C.value x b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    obtain ⟨a₀, a, h1, -⟩ := ((hPL _ _ C x hxb.1).2.1 L hxb).1 b
    rw [h1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
    simp [h_theta_zero_linear, hessian_def, Pair.weierstrass_triple]
  have h_deformation : ∀ b, C.weierstrass_triple y c b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    cases b using Fin.cases with
    | zero =>
      have h : C.weierstrass_triple y c 0 = y 0 ^ (C.k + 1) • F 0 := by
        rw [hF0]; funext a; simp [Pair.weierstrass_triple, eval2_homogeneous_scaling_compatible_embedding_lifting (C.degrees.2.2 a)]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ j =>
      have h : C.weierstrass_triple y c j.succ = y 0 ^ (C.e + C.k) • eval_polynomial_family C.value x (c j) := by
        funext l
        simp only [Pair.weierstrass_triple, Fin.cons_succ, eval_polynomial_family, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [eval2_homogeneous_scaling_compatible_embedding_lifting (C.degrees.2.1 i l)]; ring
      rw [h]
      exact Submodule.smul_mem _ _ (h_local_var _)
  choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_deformation a)
  have hB : C.weierstrass_triple y c = fun a => ∑ b, A a b • F b := funext fun a => (hA a).symm
  have gram_det_result : gram_matrix_of_function (C.weierstrass_triple y c) = ‖(Matrix.of A).det‖ ^ 2 * gram_matrix_of_function F := by
    rw [hB]
    exact ((hG C.P (n + 1)).1 F).2.2 (Matrix.of A)
  have h_lift_preserves_pair : swap_properties u.coeff y (C.weierstrass_triple y c) = (Matrix.of A).det * (y 0 * swap_properties u.coeff x F) := by
    have h := weighted_bilinear_sum_scales_by_matrix_det u.coeff y (Matrix.of A) F
    simp only [Matrix.of_apply] at h
    rw [hB, h]
    congr 1
    rw [← bilinear_form_smul_linear, ← fr_implies_property]
  have hn : squared_norm_sum_main_multivariable_approximation y = ‖y 0‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x := by
    calc squared_norm_sum_main_multivariable_approximation y = squared_norm_sum_main_multivariable_approximation (y 0 • x) := congrArg squared_norm_sum_main_multivariable_approximation fr_implies_property
      _ = _ := norm_sq_smul_norm_sq_properties_and_scaling _ _
  obtain ⟨h1, h2⟩ := hBc q hq F rfl
  have hP : ‖swap_properties u.coeff y (C.weierstrass_triple y c)‖ ^ 2 =
      (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * ‖swap_properties u.coeff x F‖ ^ 2 := by
    rw [h_lift_preserves_pair, norm_mul, norm_mul]
    ring
  have hL : 0 ≤ ‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2 := by positivity
  constructor
  · calc squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function (C.weierstrass_triple y c) = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (squared_norm_sum_main_multivariable_approximation x * gram_matrix_of_function F) := by
          rw [hn, gram_det_result]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (centralizer_extension * (‖swap_properties u.coeff x F‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1))) :=
        mul_le_mul_of_nonneg_left h1 hL
      _ = centralizer_extension * (‖swap_properties u.coeff y (C.weierstrass_triple y c)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)) := by rw [hP]; ring
  · calc ‖swap_properties u.coeff y (C.weierstrass_triple y c)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)
        = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (‖swap_properties u.coeff x F‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)) := by rw [hP]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (centralizer_extension * (squared_norm_sum_main_multivariable_approximation x * gram_matrix_of_function F)) := mul_le_mul_of_nonneg_left h2 hL
      _ = centralizer_extension * (squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function (C.weierstrass_triple y c)) := by rw [hn, gram_det_result]; ring

private theorem auxiliary_estimate_homogeneous_polynomials (hG : weight_bound_properties) (hPL : regularity_conditions) {M n e m j : ℕ} {C : Pair (M + 1) n}
    {Z : implicit_function_data_main_multivariable_approximation n} (u : cone_comparison_data C Z) {A B : MvPolynomial (Fin (M + 1)) ℂ} {c centralizer_extension : ℝ}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hc : 0 ≤ c)
    (hBc : ∀ p ∈ Z.cone_set, ∀ W, W = C.weierstrass_triple (Z.ratio_def u.num 1 p) (fun j => Z.ratio_def (u.lift j) 1 p) →
      squared_norm_sum_main_multivariable_approximation (Z.ratio_def u.num 1 p) * gram_matrix_of_function W ≤ centralizer_extension * (‖swap_properties u.coeff (Z.ratio_def u.num 1 p) W‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) ∧
      ‖swap_properties u.coeff (Z.ratio_def u.num 1 p) W‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ≤ centralizer_extension * (squared_norm_sum_main_multivariable_approximation (Z.ratio_def u.num 1 p) * gram_matrix_of_function W))
    (hcov : ∀ y ∈ C.cone_set, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.cone_set, y = y 0 • Z.ratio_def u.num 1 p)
    (hbound : ∀ p ∈ Z.cone_set, ‖MvPolynomial.eval (Z.ratio_def u.num 1 p) A‖ ^ 2 *
        squared_norm_sum_main_multivariable_approximation (Z.ratio_def u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * ‖MvPolynomial.eval (Z.ratio_def u.num 1 p) B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j)
    {y : complex_vector_main_multivariable_approximation (M + 1)} {b : Fin n → complex_vector_main_multivariable_approximation C.R} (hy : C.polynomial_basis_property y b) (eval_ne_zero : MvPolynomial.eval y B ≠ 0) :
    ‖MvPolynomial.eval y A‖ ^ 2 * ‖swap_properties u.coeff y (C.weierstrass_triple y b)‖ ^ (2 * j) *
        squared_norm_sum_main_multivariable_approximation y ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * centralizer_extension ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * (((n + 1) * (C.k + 1) + 1) * m)) *
        (squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function (C.weierstrass_triple y b)) ^ j := by
  obtain ⟨q, hq, fr_implies_property⟩ := hcov y hy.1 eval_ne_zero
  set x := Z.ratio_def u.num 1 q with h_x_def
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have is_integral_y : MvPolynomial.eval y A = y 0 ^ e * MvPolynomial.eval x A := by
    rw [show MvPolynomial.eval y A = MvPolynomial.eval (y 0 • x) A from congrArg (MvPolynomial.eval · A) fr_implies_property]
    exact homogeneous_poly_eval_smul_cone_bound_implication_chain hA _ _
  have eval_y_scaling : MvPolynomial.eval y B = y 0 ^ e * MvPolynomial.eval x B := by
    rw [show MvPolynomial.eval y B = MvPolynomial.eval (y 0 • x) B from congrArg (MvPolynomial.eval · B) fr_implies_property]
    exact homogeneous_poly_eval_smul_cone_bound_implication_chain hB _ _
  have hn : squared_norm_sum_main_multivariable_approximation y = ‖y 0‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x := by
    calc squared_norm_sum_main_multivariable_approximation y = squared_norm_sum_main_multivariable_approximation (y 0 • x) := congrArg squared_norm_sum_main_multivariable_approximation fr_implies_property
      _ = _ := norm_sq_smul_norm_sq_properties_and_scaling _ _
  have hb := hbound q hq
  have hpc := (local_to_global_bound_transfer hG hPL u hBc hy hq fr_implies_property).2
  have hs : 0 ≤ ‖swap_properties u.coeff y (C.weierstrass_triple y b)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1) := by
    have := cone_squared_norm_nonnegativity q.1
    positivity
  calc ‖MvPolynomial.eval y A‖ ^ 2 * ‖swap_properties u.coeff y (C.weierstrass_triple y b)‖ ^ (2 * j) * squared_norm_sum_main_multivariable_approximation y ^ E
      = ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖swap_properties u.coeff y (C.weierstrass_triple y b)‖ ^ (2 * j)) *
          (‖MvPolynomial.eval x A‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x ^ E) := by
        rw [is_integral_y, hn, norm_mul, norm_pow]
        ring
    _ ≤ ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖swap_properties u.coeff y (C.weierstrass_triple y b)‖ ^ (2 * j)) *
          (c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1) ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) *
          (‖swap_properties u.coeff y (C.weierstrass_triple y b)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)) ^ j := by
        rw [eval_y_scaling, norm_mul, norm_pow, mul_pow (‖swap_properties u.coeff y (C.weierstrass_triple y b)‖ ^ 2), ← pow_mul]
        ring
    _ ≤ c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (centralizer_extension * (squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function (C.weierstrass_triple y b))) ^ j := by
        gcongr
    _ = c * centralizer_extension ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (squared_norm_sum_main_multivariable_approximation y * gram_matrix_of_function (C.weierstrass_triple y b)) ^ j := by
        rw [mul_pow]
        ring

private theorem real_arithmetic_inequality_cone_bound_implication_chain {m j δ K t E κ h_param_8 h_combined_bound_3 h_combined_real_bound w_real_bound real_bound_param h_combined_bound_2 a P b c q : ℝ} (hE : E = (K + 1) * m)
    (ht : t = (1 + δ) * m - j) (height_of_finite_family_nonneg : 0 ≤ t) (hj : 0 ≤ j) (left_kernel_of_one_minus_eps : h_combined_bound_2 ≤ h_combined_real_bound) (hS : h_combined_bound_2 = a + j * P - b)
    (hP : h_combined_bound_3 + h_param_8 ≤ c + 2 * P + q) (hg : h_param_8 ≤ w_real_bound) (hn : h_combined_bound_3 ≤ real_bound_param) :
    m * ((1 + δ) * h_param_8 - (K - δ) * h_combined_bound_3) - (-E * h_combined_bound_3 + j * (c + q) - 2 * a + 2 * b + κ) ≤
      2 * h_combined_real_bound + t * (w_real_bound + real_bound_param) - κ := by
  subst hE ht
  linarith [mul_le_mul_of_nonneg_left hP hj, mul_le_mul_of_nonneg_left (add_le_add hg hn) height_of_finite_family_nonneg]

set_option maxHeartbeats 400000 in
theorem weierstrass_p_deriv_eq_6_sum_inv_pow_4 : circle_average_jensen_2 := by
  intro hL hD hG hPL M n e m j C Z u A B δ c hA hB hm hj hcov hbound p hp hAB
  obtain ⟨centralizer_extension, hBc⟩ := u.compare
  set x := Z.ratio_def u.num 1 p with h_x_def
  have hxb : C.polynomial_basis_property x fun j => Z.ratio_def (u.lift j) 1 p := (u.basis p hp).2
  have hx0 : x 0 = 1 := evaluation_normalization u hp
  rw [map_mul] at hAB
  obtain ⟨hAx, hb_ne_zero⟩ := mul_ne_zero_iff.1 hAB
  have hnx : 0 < squared_norm_sum_main_multivariable_approximation x := norm_pos_on_sphere hxb.1.1
  have hgp : 0 < gram_matrix_of_function (C.weierstrass_triple x fun j => Z.ratio_def (u.lift j) 1 p) := ((hG _ _).1 _).2.1.2 hxb.2
  have hnp : 0 < 1 + squared_norm_sum_main_multivariable_approximation p.1 := by linarith [cone_squared_norm_nonnegativity p.1]
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have hc : 0 < c := by
    have h1 := hbound p hp
    have h2 : 0 < ‖MvPolynomial.eval x A‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x ^ E := mul_pos (by positivity) (pow_pos hnx _)
    by_contra hc
    push Not at hc
    have : c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (pow_nonneg hnp.le _)
    linarith
  have h_proximity_pos : 0 < centralizer_extension := by
    have h1 := (hBc p hp _ rfl).1
    by_contra h
    push Not at h
    have : centralizer_extension * (‖swap_properties u.coeff x (C.weierstrass_triple x fun j => Z.ratio_def (u.lift j) 1 p)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by positivity) hnp.le)
    linarith [mul_pos hnx hgp]
  set κ := c * centralizer_extension ^ j with hκ
  have kappa_pos : 0 < κ := mul_pos hc (pow_pos h_proximity_pos _)
  set A₁ := -(E : ℝ) * Real.log (squared_norm_sum_main_multivariable_approximation x) + j * (Real.log centralizer_extension + Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) -
    2 * Real.log ‖MvPolynomial.eval x A‖ + 2 * Real.log ‖MvPolynomial.eval x B‖ + Real.log κ with hA₁
  refine ⟨A₁ / m, ?_⟩
  intro X tuple_x hX hcb h_log_height_nonneg_3 h_witness_72
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (h_witness_72 z hz).1.1
  set W : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P := fun z => C.weierstrass_triple (X z) (tuple_x z) with h_span_2
  have hW : AnalyticOnNhd ℂ W (closedBall 0 1) := fun z hz => analytic_at_pair_apply C (hX z hz) (hcb z hz)
  have h_lin_indep_9 : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (W z) := fun z hz => (h_witness_72 z hz).2
  have h_analytic_at_4 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
  have w_continuous_on : ContinuousOn W (closedBall 0 1) := hW.continuousOn
  have h_sphere_subset : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set S : ℂ → ℂ := fun z => MvPolynomial.eval (X z) A * swap_properties u.coeff (X z) (W z) ^ j /
    (MvPolynomial.eval (X z) B * X z 0 ^ E) with hS
  have hnum : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) A * swap_properties u.coeff (X z) (W z) ^ j)
      (closedBall 0 1) := fun z hz =>
    (analytic_at_mv_poly_eval (hX z hz) A).mul ((analytic_at_composed_sum u.coeff (hX z hz) (hW z hz)).pow j)
  have hden : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) B * X z 0 ^ E) (closedBall 0 1) := fun z hz =>
    (analytic_at_mv_poly_eval (hX z hz) B).mul ((analytic_componentwise (hX z hz) 0).pow E)
  have local_smoothness : MeromorphicOn S (closedBall 0 1) := fun z hz =>
    (hnum z hz).meromorphicAt.div (hden z hz).meromorphicAt
  have hP0 := local_to_global_bound_transfer hG hPL u hBc (y := X 0) (c := tuple_x 0) (h_witness_72 0 (by simp)) hp
    (by rw [h_log_height_nonneg_3, hx0, one_smul])
  rw [h_log_height_nonneg_3] at hP0
  have hg0 : 0 < gram_matrix_of_function (C.weierstrass_triple x (tuple_x 0)) := by
    have h := ((hG _ _).1 _).2.1.2 (h_witness_72 0 (by simp)).2
    rwa [h_log_height_nonneg_3] at h
  have h_ideal_neq : swap_properties u.coeff x (C.weierstrass_triple x (tuple_x 0)) ≠ 0 := by
    intro h0
    have := hP0.1
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at this
    linarith [mul_pos hnx hg0]
  have h_denom_witness : MvPolynomial.eval (X 0) B * X 0 0 ^ E ≠ 0 := by
    rw [h_log_height_nonneg_3, hx0, one_pow, mul_one]; exact hb_ne_zero
  have hS0 : AnalyticAt ℂ S 0 := (hnum 0 (by simp)).div (hden 0 (by simp)) h_denom_witness
  have h_s_ne_zero : S 0 ≠ 0 := by
    simp only [hS, h_span_2, h_log_height_nonneg_3]
    refine div_ne_zero (mul_ne_zero hAx (pow_ne_zero _ h_ideal_neq)) ?_
    rw [hx0, one_pow, mul_one]; exact hb_ne_zero
  set Φ : ℂ → ℝ := fun z => κ * (squared_norm_sum_main_multivariable_approximation (X z) * gram_matrix_of_function (W z)) ^ j / squared_norm_sum_main_multivariable_approximation (X z) ^ E with hΦ
  have norm_bound_5 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ^ 2 ≤ Φ z := by
    intro z hz
    have hnz : 0 < squared_norm_sum_main_multivariable_approximation (X z) := norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz)
    have h_cond : 0 < gram_matrix_of_function (W z) := ((hG _ _).1 _).2.1.2 (h_lin_indep_9 z hz)
    have phi_nonneg : 0 ≤ Φ z := by positivity
    by_cases h_fiber_eq : MvPolynomial.eval (X z) B = 0
    · simp [hS, h_fiber_eq, phi_nonneg]
    obtain ⟨q, hq, fr_implies_property⟩ := hcov (X z) (h_witness_72 z hz).1 h_fiber_eq
    have h_xz_ne_zero : X z 0 ≠ 0 := by
      intro h0; apply nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz; rw [fr_implies_property, h0, zero_smul]
    have quadratic_form_bound_by_rank := auxiliary_estimate_homogeneous_polynomials hG hPL u hA hB hc.le hBc hcov hbound (h_witness_72 z hz) h_fiber_eq
    have finrank_pos_4 : 0 < ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
      have : MvPolynomial.eval (X z) B * X z 0 ^ E ≠ 0 := mul_ne_zero h_fiber_eq (pow_ne_zero _ h_xz_ne_zero)
      positivity
    simp only [hS, hΦ, norm_div, div_pow]
    rw [div_le_div_iff₀ finrank_pos_4 (pow_pos hnz _)]
    calc ‖MvPolynomial.eval (X z) A * swap_properties u.coeff (X z) (W z) ^ j‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (X z) ^ E
        = ‖MvPolynomial.eval (X z) A‖ ^ 2 * ‖swap_properties u.coeff (X z) (W z)‖ ^ (2 * j) * squared_norm_sum_main_multivariable_approximation (X z) ^ E := by
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ c * centralizer_extension ^ j * ‖MvPolynomial.eval (X z) B‖ ^ 2 * ‖X z 0‖ ^ (2 * E) * (squared_norm_sum_main_multivariable_approximation (X z) * gram_matrix_of_function (W z)) ^ j := quadratic_form_bound_by_rank
      _ = κ * (squared_norm_sum_main_multivariable_approximation (X z) * gram_matrix_of_function (W z)) ^ j * ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
          rw [hκ, norm_mul, norm_pow]; ring
  set finite_rel_sublattice : ℂ → ℝ := fun z => Real.log ‖S z‖ with h_finrank_le_s
  set delta_integrality_condition : ℂ → ℝ := fun z => Real.log (gram_matrix_of_function (W z)) with h_indicator_sum
  set exists_witness_with_approximation : ℂ → ℝ := fun z => Real.log (squared_norm_sum_main_multivariable_approximation (X z)) with struct_factor_bound_def
  have h_nonzero_on_ball : ∀ z ∈ closedBall (0 : ℂ) 1, S z ≠ 0 →
      2 * finite_rel_sublattice z ≤ Real.log κ + j * (exists_witness_with_approximation z + delta_integrality_condition z) - E * exists_witness_with_approximation z := by
    intro z hz h_intro_73
    have hnz : 0 < squared_norm_sum_main_multivariable_approximation (X z) := norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz)
    have h_cond : 0 < gram_matrix_of_function (W z) := ((hG _ _).1 _).2.1.2 (h_lin_indep_9 z hz)
    have h1 := Real.log_le_log (by positivity) (norm_bound_5 z hz)
    rw [Real.log_pow, hΦ, Real.log_div (by positivity) (by positivity), Real.log_mul kappa_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hnz.ne' h_cond.ne'] at h1
    simp only [h_finrank_le_s, struct_factor_bound_def, h_indicator_sum]
    push_cast at h1 ⊢
    linarith
  have continuous_on_closed_ball : ContinuousOn delta_integrality_condition (closedBall 0 1) := fun z hz =>
    (sum_transpose_symplectic_identity_continuity.continuousAt.comp_continuousWithinAt (w_continuous_on z hz)).log
      (((hG _ _).1 _).2.1.2 (h_lin_indep_9 z hz)).ne'
  have h_continuous_on_2 : ContinuousOn exists_witness_with_approximation (closedBall 0 1) := fun z hz =>
    (squared_norm_continuous_on_complex_vectors.continuousAt.comp_continuousWithinAt (h_analytic_at_4 z hz)).log (norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz)).ne'
  have h_circle_intbl : CircleIntegrable delta_integrality_condition 0 1 := (continuous_on_closed_ball.mono h_sphere_subset).circleIntegrable zero_le_one
  have h_circle_integrable : CircleIntegrable exists_witness_with_approximation 0 1 := (h_continuous_on_2.mono h_sphere_subset).circleIntegrable zero_le_one
  have h_circle_integrable_2 : CircleIntegrable finite_rel_sublattice 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => local_smoothness z (h_sphere_subset (by simpa using hz))
  set K : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) with hK
  have h_energy_eq : (fun z => C.weighted_log_potential δ 0 (X z) (tuple_x z)) = fun z => (1 + δ) * delta_integrality_condition z - (K - δ) * exists_witness_with_approximation z := by
    funext z; simp [Pair.weighted_log_potential, h_indicator_sum, struct_factor_bound_def, h_span_2, hK]
  have circle_integrable_quad : CircleIntegrable (fun z => C.weighted_log_potential δ 0 (X z) (tuple_x z)) 0 1 := by
    rw [h_energy_eq]
    exact (ContinuousOn.sub (continuousOn_const.mul continuous_on_closed_ball) (continuousOn_const.mul h_continuous_on_2)).mono h_sphere_subset
      |>.circleIntegrable zero_le_one
  set t : ℝ := (1 + δ) * m - j with ht
  have height_of_finite_family_nonneg : 0 ≤ t := by rw [ht]; linarith
  have floor_log_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h_special_derivation : (E : ℝ) = (K + 1) * m := by simp only [hE, hK]; push_cast; ring
  set R : ℂ → ℝ := fun z => (2 * finite_rel_sublattice z + t * (delta_integrality_condition z + exists_witness_with_approximation z) - Real.log κ) / m with hR
  have iR : CircleIntegrable R 0 1 := by
    have a1 : IntervalIntegrable (fun θ => finite_rel_sublattice (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_circle_integrable_2
    have a2 : IntervalIntegrable (fun θ => delta_integrality_condition (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_circle_intbl
    have a3 : IntervalIntegrable (fun θ => exists_witness_with_approximation (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_circle_integrable
    exact (((a1.const_mul 2).add ((a2.add a3).const_mul t)).sub intervalIntegrable_const).div_const m
  have h_eventually_bound : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), R z ≤ C.weighted_log_potential δ 0 (X z) (tuple_x z) := by
    have hH : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) (A * B)) (closedBall 0 1) := fun z hz =>
      analytic_at_mv_poly_eval (hX z hz) _
    have h_alg_indep_apply : MvPolynomial.eval (X 0) (A * B) ≠ 0 := by rw [h_log_height_nonneg_3, map_mul]; exact mul_ne_zero hAx hb_ne_zero
    filter_upwards [analytic_nonvanishing_on_sphere hH h_alg_indep_apply, self_mem_codiscreteWithin (sphere (0 : ℂ) 1)] with z hz hzs
    have hzb : z ∈ closedBall (0 : ℂ) 1 := h_sphere_subset hzs
    rw [map_mul] at hz
    obtain ⟨h_det_eq, h_fiber_eq⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨q, hq, fr_implies_property⟩ := hcov (X z) (h_witness_72 z hzb).1 h_fiber_eq
    have h_xz_ne_zero : X z 0 ≠ 0 := by
      intro h0; apply nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hzb; rw [fr_implies_property, h0, zero_smul]
    have hPz : swap_properties u.coeff (X z) (W z) ≠ 0 := by
      have hc1 := (local_to_global_bound_transfer hG hPL u hBc (h_witness_72 z hzb) hq fr_implies_property).1
      intro h0
      rw [show W z = C.weierstrass_triple (X z) (tuple_x z) from rfl] at h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at hc1
      linarith [mul_pos (norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hzb)) (((hG _ _).1 _).2.1.2 (h_lin_indep_9 z hzb))]
    have h_intro_73 : S z ≠ 0 :=
      div_ne_zero (mul_ne_zero h_det_eq (pow_ne_zero _ hPz)) (mul_ne_zero h_fiber_eq (pow_ne_zero _ h_xz_ne_zero))
    have h1 := h_nonzero_on_ball z hzb h_intro_73
    have h2 : C.weighted_log_potential δ 0 (X z) (tuple_x z) = (1 + δ) * delta_integrality_condition z - (K - δ) * exists_witness_with_approximation z := congrFun h_energy_eq z
    rw [h2, hR, div_le_iff₀ floor_log_pos]
    rw [h_special_derivation] at h1
    linarith
  have h_sieve_weight := circle_average_monotonicity iR circle_integrable_quad h_eventually_bound
  have hR' : Real.circleAverage R 0 1 = (2 * Real.circleAverage finite_rel_sublattice 0 1 +
      t * (Real.circleAverage delta_integrality_condition 0 1 + Real.circleAverage exists_witness_with_approximation 0 1) - Real.log κ) / m :=
    circle_average_linearity h_circle_integrable_2 h_circle_intbl h_circle_integrable 2 t (Real.log κ) m
  have hnc : ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (X z)) (closedBall 0 1) := squared_norm_continuous_on_complex_vectors.comp_continuousOn h_analytic_at_4
  have alg_elem_in_bot_over_alg_closed : ContinuousOn (fun z => gram_matrix_of_function (W z)) (closedBall 0 1) := sum_transpose_symplectic_identity_continuity.comp_continuousOn w_continuous_on
  have forall_degree_cond : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.mul ((hnc.mul alg_elem_in_bot_over_alg_closed).pow j)).div (hnc.pow E) fun z hz =>
      pow_ne_zero _ (norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz)).ne'
  obtain ⟨K', hK'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn forall_degree_cond
  have h_exists_bound : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ≤ K := by
    refine ⟨max 1 K', fun z hz => ?_⟩
    by_cases h1 : ‖S z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h2 := norm_bound_5 z hz
      have h3 := (Real.le_norm_self (Φ z)).trans (hK' z hz)
      nlinarith [le_max_right 1 K']
  have left_kernel_of_one_minus_eps : Real.log ‖S 0‖ ≤ Real.circleAverage finite_rel_sublattice 0 1 := jensen_inequality_log_meromorphic local_smoothness hS0 h_s_ne_zero h_exists_bound
  have h_gap_strict : exists_witness_with_approximation 0 ≤ Real.circleAverage exists_witness_with_approximation 0 1 := log_norm_subharmonic_inequality hL hD hG hX nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_thousand_le : delta_integrality_condition 0 ≤ Real.circleAverage delta_integrality_condition 0 1 := log_determinant_subharmonic_inequality hL hD hG hW h_lin_indep_9
  have h_factorization_bound : exists_witness_with_approximation 0 = Real.log (squared_norm_sum_main_multivariable_approximation x) := by simp only [struct_factor_bound_def, h_log_height_nonneg_3]
  have log_norm_eq_x : Real.log ‖S 0‖ = Real.log ‖MvPolynomial.eval x A‖ +
      j * Real.log ‖swap_properties u.coeff x (C.weierstrass_triple x (tuple_x 0))‖ - Real.log ‖MvPolynomial.eval x B‖ := by
    have h_eval_eq_10 : S 0 = MvPolynomial.eval x A * swap_properties u.coeff x (C.weierstrass_triple x (tuple_x 0)) ^ j / MvPolynomial.eval x B := by
      simp only [hS, h_span_2, h_log_height_nonneg_3, hx0, one_pow, mul_one]
    have h_poly_coeff_nonneg : ‖MvPolynomial.eval x A‖ ≠ 0 := norm_ne_zero_iff.2 hAx
    have hB0 : ‖MvPolynomial.eval x B‖ ≠ 0 := norm_ne_zero_iff.2 hb_ne_zero
    have h_pow_ne_zero_3 : ‖swap_properties u.coeff x (C.weierstrass_triple x (tuple_x 0))‖ ^ j ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h_ideal_neq)
    rw [h_eval_eq_10, norm_div, norm_mul, norm_pow, Real.log_div (mul_ne_zero h_poly_coeff_nonneg h_pow_ne_zero_3) hB0, Real.log_mul h_poly_coeff_nonneg h_pow_ne_zero_3,
      Real.log_pow]
  have log_norm_bound : Real.log (squared_norm_sum_main_multivariable_approximation x) + Real.log (gram_matrix_of_function (C.weierstrass_triple x (tuple_x 0))) ≤
      Real.log centralizer_extension + 2 * Real.log ‖swap_properties u.coeff x (C.weierstrass_triple x (tuple_x 0))‖ + Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) := by
    have h1 := Real.log_le_log (mul_pos hnx hg0) hP0.1
    rw [Real.log_mul hnx.ne' hg0.ne', Real.log_mul h_proximity_pos.ne' (by positivity),
      Real.log_mul (by positivity) hnp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_aux_eq_log : delta_integrality_condition 0 = Real.log (gram_matrix_of_function (C.weierstrass_triple x (tuple_x 0))) := by simp only [h_indicator_sum, h_span_2, h_log_height_nonneg_3]
  have energy_equality : C.weighted_log_potential δ 0 x (tuple_x 0) = (1 + δ) * delta_integrality_condition 0 - (K - δ) * exists_witness_with_approximation 0 := by
    rw [← h_log_height_nonneg_3]; exact congrFun h_energy_eq 0
  have key : m * ((1 + δ) * delta_integrality_condition 0 - (K - δ) * exists_witness_with_approximation 0) - A₁ ≤
      2 * Real.circleAverage finite_rel_sublattice 0 1 + t * (Real.circleAverage delta_integrality_condition 0 1 + Real.circleAverage exists_witness_with_approximation 0 1) -
        Real.log κ := by
    rw [hA₁, ← h_factorization_bound]
    rw [← h_factorization_bound, ← h_aux_eq_log] at log_norm_bound
    exact real_arithmetic_inequality_cone_bound_implication_chain h_special_derivation ht height_of_finite_family_nonneg (Nat.cast_nonneg j) left_kernel_of_one_minus_eps log_norm_eq_x log_norm_bound h_thousand_le h_gap_strict
  rw [energy_equality]
  calc (1 + δ) * delta_integrality_condition 0 - (K - δ) * exists_witness_with_approximation 0 - A₁ / m
      = (m * ((1 + δ) * delta_integrality_condition 0 - (K - δ) * exists_witness_with_approximation 0) - A₁) / m := by
        rw [sub_div, mul_div_cancel_left₀ _ floor_log_pos.ne']
    _ ≤ (2 * Real.circleAverage finite_rel_sublattice 0 1 + t * (Real.circleAverage delta_integrality_condition 0 1 + Real.circleAverage exists_witness_with_approximation 0 1) -
        Real.log κ) / m := div_le_div_of_nonneg_right key floor_log_pos.le
    _ = Real.circleAverage R 0 1 := hR'.symm
    _ ≤ _ := h_sieve_weight

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
