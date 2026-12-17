import Proofs.viscosity_solution_equiv
import Proofs.circle_average_jensen

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_jensen_2.circle_average_jensen

private theorem norm_sq_nonneg_norm_sq_properties_and_scaling {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem norm_continuity {ι : Type} [Fintype ι] : Continuous fun v : ι → ℂ => squared_norm_sum_main_multivariable_approximation v := by
  unfold squared_norm_sum_main_multivariable_approximation; fun_prop

private theorem continuous_map_B {N k : ℕ} : Continuous fun B : Fin k → complex_vector_main_multivariable_approximation N => inner_product_of_up_maps_formula B := by
  unfold inner_product_of_up_maps_formula
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop


private theorem smooth_2 {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (fun y : ι → ℂ => squared_norm_sum_main_multivariable_approximation y) := by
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

private theorem mv_poly_analytic {N : ℕ} {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : AnalyticAt ℂ X z)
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

private theorem log_norm_subharmonic_inequality (hL : second_derivative_axioms) (hD : circle_average_identities) (hG : weight_bound_properties) {N : ℕ}
    {w : ℂ → complex_vector_main_multivariable_approximation N} (hw : AnalyticOnNhd ℂ w (closedBall 0 1)) (kernel_nonzero : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0) :
    Real.log (squared_norm_sum_main_multivariable_approximation (w 0)) ≤ Real.circleAverage (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) 0 1 := by
  have hf : ∀ y : complex_vector_main_multivariable_approximation N, y ≠ 0 → ContDiffAt ℝ 2 (fun y : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation y)) y := fun y hy =>
    (smooth_2.contDiffAt.of_le (by norm_cast)).log (norm_pos_on_sphere hy).ne'
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) z := fun z hz =>
    (hf (w z) (kernel_nonzero z hz)).comp z ((hw z hz).contDiffAt.restrict_scalars ℝ)
  have h_cont_diff_4 := hD.1 _ hu
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h_main_hypothesis : complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) z 1 =
        complex_hessian_quadratic_form_main_multivariable_approximation (fun y : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation y)) (w z) (fderiv ℂ w z 1) :=
      hL.2.1 ℂ (complex_vector_main_multivariable_approximation N) (fun y => Real.log (squared_norm_sum_main_multivariable_approximation y)) w z 1 (hf (w z) (kernel_nonzero z hz')) (hw z hz')
    have schur_complement_nonneg := ((hG N 0).2 (w z) (kernel_nonzero z hz')).2 (fderiv ℂ w z 1)
    have nonvanishing_log_representation : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) (by simpa using (mem_ball_zero_iff.1 hz).le))
    rw [h_main_hypothesis, schur_complement_nonneg.1]
    exact mul_nonneg (mul_nonneg (by positivity) nonvanishing_log_representation) schur_complement_nonneg.2.1
  linarith

private theorem log_determinant_subharmonic_inequality (hL : second_derivative_axioms) (hD : circle_average_identities) (hG : weight_bound_properties) {N k : ℕ}
    {B : ℂ → Fin k → complex_vector_main_multivariable_approximation N} (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (kernel_nonzero : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (B z)) :
    Real.log (inner_product_of_up_maps_formula (B 0)) ≤ Real.circleAverage (fun z => Real.log (inner_product_of_up_maps_formula (B z))) 0 1 := by
  set eqv := Fintype.equivFin (Fin k → Fin N)
  set w : ℂ → complex_vector_main_multivariable_approximation (Fintype.card (Fin k → Fin N)) := fun z β => reindexed_matrix_det (B z) (eqv.symm β)
  have gram_det_result : ∀ z, (k.factorial : ℝ) * inner_product_of_up_maps_formula (B z) = squared_norm_sum_main_multivariable_approximation (w z) := fun z => by
    have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (w z) = squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det (B z)) := by
      unfold squared_norm_sum_main_multivariable_approximation
      exact Fintype.sum_equiv eqv.symm _ _ fun β => rfl
    rw [analytic_at_squared_norm]
    exact ((hG N k).1 (B z)).1
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < inner_product_of_up_maps_formula (B z) := fun z hz => ((hG N k).1 (B z)).2.1.2 (kernel_nonzero z hz)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hw : AnalyticOnNhd ℂ w (closedBall 0 1) := fun z hz =>
    AnalyticAt.pi fun β => analytic_matrix_minor (hB z hz) _
  have h_ne_zero_3 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < squared_norm_sum_main_multivariable_approximation (w z) := fun z hz => by
    rw [← gram_det_result z]
    exact mul_pos hfac (hpos z hz)
  have w_ne_zero : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0 := fun z hz h => by
    have h1 := h_ne_zero_3 z hz
    rw [h] at h1
    simp [squared_norm_sum_main_multivariable_approximation] at h1
  have nonvanishing_log_representation : ∀ z ∈ closedBall (0 : ℂ) 1,
      Real.log (inner_product_of_up_maps_formula (B z)) = Real.log (squared_norm_sum_main_multivariable_approximation (w z)) - Real.log k.factorial := fun z hz => by
    rw [← gram_det_result z, Real.log_mul hfac.ne' (hpos z hz).ne']
    ring
  have hcont : ContinuousOn (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z))) (sphere 0 1) := fun z hz =>
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    ((smooth_2.continuous.continuousAt.comp (hw z hz').continuousAt).log (h_ne_zero_3 z hz').ne').continuousWithinAt
  have key := log_norm_subharmonic_inequality hL hD hG hw w_ne_zero
  rw [nonvanishing_log_representation 0 (by simp), Real.circleAverage_congr_sphere (f₂ := fun z => Real.log (squared_norm_sum_main_multivariable_approximation (w z)) - Real.log k.factorial)
    (fun z hz => nonvanishing_log_representation z (sphere_subset_closedBall (by simpa using hz))),
    Real.circleAverage_fun_sub (hcont.circleIntegrable zero_le_one) (circleIntegrable_const _ _ _),
    Real.circleAverage_const]
  linarith

private theorem analytic_at_composed_sum {N k : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) {X : ℂ → complex_vector_main_multivariable_approximation N}
    {B : ℂ → Fin k → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => swap_properties l (X w) (B w)) z := by
  unfold swap_properties
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ => ?_
  have h_not_in_ideal : AnalyticAt ℂ (fun w => X w i) z :=
    ((ContinuousLinearMap.proj i : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ).analyticAt _).comp hX
  exact analyticAt_const.mul (h_not_in_ideal.mul (analytic_matrix_minor hB α))


private theorem homogeneous_poly_scaling_gaussian_integral_polynomial {N e : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : Q.IsHomogeneous e)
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

private theorem evaluation_at_zero_is_one {M n : ℕ} {C : Cone (M + 1) n} {Z : implicit_function_data_main_multivariable_approximation n} (u : cone_comparison_data C Z) {p : complex_vector_main_multivariable_approximation n × ℂ}
    (hp : p ∈ Z.cone_set) : u.evaluation_2 p 0 = 1 := by
  have h := hp.2
  simp only [cone_comparison_data.evaluation_2, implicit_function_data_main_multivariable_approximation.ratio_def, u.num_zero, ring_hom_from_pq]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ h)

private theorem determinant_expansion_coefficient {N k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → complex_vector_main_multivariable_approximation N) (α : Fin k → Fin N) :
    reindexed_matrix_det (fun a => ∑ b, A a b • F b) α = A.det * reindexed_matrix_det F α := by
  unfold reindexed_matrix_det
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem determinant_linearity {N k : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : complex_vector_main_multivariable_approximation N)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → complex_vector_main_multivariable_approximation N) :
    swap_properties l y (fun a => ∑ b, A a b • F b) = A.det * swap_properties l y F := by
  simp only [swap_properties, determinant_expansion_coefficient, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem scalar_homogeneity_main_multivariable_approximation {N k : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (c : ℂ) (y : complex_vector_main_multivariable_approximation N)
    (F : Fin k → complex_vector_main_multivariable_approximation N) : swap_properties l (c • y) F = c * swap_properties l y F := by
  simp only [swap_properties, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem norm_bound_transfer_main_multivariable_approximation (hG : weight_bound_properties) (hC : cone_regularization_property) {M n : ℕ} {C : Cone (M + 1) n} {Z : implicit_function_data_main_multivariable_approximation n}
    (u : cone_comparison_data C Z) {centralizer_extension : ℝ}
    (hBc : ∀ p ∈ Z.cone_set, squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) * inner_product_of_up_maps_formula (fun a => Z.ratio_def (u.num a) u.e p) ≤
        centralizer_extension * (‖swap_properties u.coeff (u.evaluation_2 p) fun a => Z.ratio_def (u.num a) u.e p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) ∧
      ‖swap_properties u.coeff (u.evaluation_2 p) fun a => Z.ratio_def (u.num a) u.e p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ≤
        centralizer_extension * (squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) * inner_product_of_up_maps_formula fun a => Z.ratio_def (u.num a) u.e p))
    {y : complex_vector_main_multivariable_approximation (M + 1)} {B : Fin (n + 1) → complex_vector_main_multivariable_approximation (M + 1)} (hy : C.matrix_submodule_retraction y B) {q : complex_vector_main_multivariable_approximation n × ℂ}
    (hq : q ∈ Z.cone_set) (fr_implies_property : y = y 0 • u.evaluation_2 q) :
    squared_norm_sum_main_multivariable_approximation y * inner_product_of_up_maps_formula B ≤ centralizer_extension * (‖swap_properties u.coeff y B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)) ∧
      ‖swap_properties u.coeff y B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1) ≤ centralizer_extension * (squared_norm_sum_main_multivariable_approximation y * inner_product_of_up_maps_formula B) := by
  obtain ⟨hyp, hyT, -⟩ := hy
  set x := u.evaluation_2 q with h_x_def
  set F : Fin (n + 1) → complex_vector_main_multivariable_approximation (M + 1) := fun a => Z.ratio_def (u.num a) u.e q with h_theta_zero_linear
  have hfr : C.matrix_submodule_retraction x F := u.frame q hq
  have hl : y 0 ≠ 0 := by
    intro h
    apply hyp.1
    rw [fr_implies_property, h, zero_smul]
  have hx : (y 0)⁻¹ • y = x := by
    calc (y 0)⁻¹ • y = (y 0)⁻¹ • (y 0 • x) := congrArg (fun v => (y 0)⁻¹ • v) fr_implies_property
      _ = x := by rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
  have h_deformation : ∀ a, B a ∈ Submodule.span ℂ (Set.range F) := by
    intro a
    have ht : C.busemann_retraction_structure x (B a) := by
      have := (((hC (M + 1) n C).2.2 y hyp).1 (y 0)⁻¹ (inv_ne_zero hl)).2 (B a) (hyT a)
      rwa [hx] at this
    exact ((hC (M + 1) n C).2.2 x hfr.1).2.2.1 F hfr (B a) ht
  choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_deformation a)
  have hB : B = fun a => ∑ b, A a b • F b := funext fun a => (hA a).symm
  have gram_det_result : inner_product_of_up_maps_formula B = ‖(Matrix.of A).det‖ ^ 2 * inner_product_of_up_maps_formula F := by
    rw [hB]
    exact ((hG (M + 1) (n + 1)).1 F).2.2 (Matrix.of A)
  have h_lift_preserves_pair : swap_properties u.coeff y B = (Matrix.of A).det * (y 0 * swap_properties u.coeff x F) := by
    have h := determinant_linearity u.coeff y (Matrix.of A) F
    simp only [Matrix.of_apply] at h
    rw [hB, h]
    congr 1
    rw [← scalar_homogeneity_main_multivariable_approximation, ← fr_implies_property]
  have hn : squared_norm_sum_main_multivariable_approximation y = ‖y 0‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x := by
    calc squared_norm_sum_main_multivariable_approximation y = squared_norm_sum_main_multivariable_approximation (y 0 • x) := congrArg squared_norm_sum_main_multivariable_approximation fr_implies_property
      _ = _ := norm_sq_smul_norm_sq_properties_and_scaling _ _
  obtain ⟨h1, h2⟩ := hBc q hq
  have hP : ‖swap_properties u.coeff y B‖ ^ 2 = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * ‖swap_properties u.coeff x F‖ ^ 2 := by
    rw [h_lift_preserves_pair, norm_mul, norm_mul]
    ring
  have hL : 0 ≤ ‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2 := by positivity
  constructor
  · calc squared_norm_sum_main_multivariable_approximation y * inner_product_of_up_maps_formula B = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (squared_norm_sum_main_multivariable_approximation x * inner_product_of_up_maps_formula F) := by rw [hn, gram_det_result]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (centralizer_extension * (‖swap_properties u.coeff x F‖ ^ 2 * (1 +          squared_norm_sum_main_multivariable_approximation q.1))) :=
        mul_le_mul_of_nonneg_left h1 hL
      _ = centralizer_extension * (‖swap_properties u.coeff y B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)) := by rw [hP]; ring
  · calc ‖swap_properties u.coeff y B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)
        = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (‖swap_properties u.coeff x F‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)) := by rw [hP]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (centralizer_extension * (squared_norm_sum_main_multivariable_approximation x * inner_product_of_up_maps_formula F)) := mul_le_mul_of_nonneg_left h2 hL
      _ = centralizer_extension * (squared_norm_sum_main_multivariable_approximation y * inner_product_of_up_maps_formula B) := by rw [hn, gram_det_result]; ring

private theorem polynomial_norm_bound_global (hG : weight_bound_properties) (hC : cone_regularization_property) {M n e m j : ℕ} {C : Cone (M + 1) n}
    {Z : implicit_function_data_main_multivariable_approximation n} (u : cone_comparison_data C Z) {A B : MvPolynomial (Fin (M + 1)) ℂ} {c centralizer_extension : ℝ}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hc : 0 ≤ c)
    (hBc : ∀ p ∈ Z.cone_set, squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) * inner_product_of_up_maps_formula (fun a => Z.ratio_def (u.num a) u.e p) ≤
        centralizer_extension * (‖swap_properties u.coeff (u.evaluation_2 p) fun a => Z.ratio_def (u.num a) u.e p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) ∧
      ‖swap_properties u.coeff (u.evaluation_2 p) fun a => Z.ratio_def (u.num a) u.e p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ≤
        centralizer_extension * (squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) * inner_product_of_up_maps_formula fun a => Z.ratio_def (u.num a) u.e p))
    (hcov : ∀ y ∈ C.cone_set, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.cone_set, y = y 0 • u.evaluation_2 p)
    (hbound : ∀ p ∈ Z.cone_set, ‖MvPolynomial.eval (u.evaluation_2 p) A‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) ^ ((n + 2) * m) ≤
      c * ‖MvPolynomial.eval (u.evaluation_2 p) B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j)
    {y : complex_vector_main_multivariable_approximation (M + 1)} {F : Fin (n + 1) → complex_vector_main_multivariable_approximation (M + 1)} (hy : C.matrix_submodule_retraction y F) (eval_ne_zero : MvPolynomial.eval y B ≠ 0) :
    ‖MvPolynomial.eval y A‖ ^ 2 * ‖swap_properties u.coeff y F‖ ^ (2 * j) * squared_norm_sum_main_multivariable_approximation y ^ ((n + 2) * m) ≤
      c * centralizer_extension ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * ((n + 2) * m)) * (squared_norm_sum_main_multivariable_approximation y * inner_product_of_up_maps_formula F) ^ j := by
  obtain ⟨q, hq, fr_implies_property⟩ := hcov y hy.1 eval_ne_zero
  set x := u.evaluation_2 q with h_x_def
  set E := (n + 2) * m with hE
  have is_integral_y : MvPolynomial.eval y A = y 0 ^ e * MvPolynomial.eval x A := by
    rw [show MvPolynomial.eval y A = MvPolynomial.eval (y 0 • x) A from congrArg (MvPolynomial.eval · A) fr_implies_property]
    exact homogeneous_poly_scaling_gaussian_integral_polynomial hA _ _
  have eval_y_scaling : MvPolynomial.eval y B = y 0 ^ e * MvPolynomial.eval x B := by
    rw [show MvPolynomial.eval y B = MvPolynomial.eval (y 0 • x) B from congrArg (MvPolynomial.eval · B) fr_implies_property]
    exact homogeneous_poly_scaling_gaussian_integral_polynomial hB _ _
  have hn : squared_norm_sum_main_multivariable_approximation y = ‖y 0‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x := by
    calc squared_norm_sum_main_multivariable_approximation y = squared_norm_sum_main_multivariable_approximation (y 0 • x) := congrArg squared_norm_sum_main_multivariable_approximation fr_implies_property
      _ = _ := norm_sq_smul_norm_sq_properties_and_scaling _ _
  have hb := hbound q hq
  have hpc := (norm_bound_transfer_main_multivariable_approximation hG hC u hBc hy hq fr_implies_property).2
  have hs : 0 ≤ ‖swap_properties u.coeff y F‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1) := by
    have := norm_sq_nonneg_norm_sq_properties_and_scaling q.1
    positivity
  calc ‖MvPolynomial.eval y A‖ ^ 2 * ‖swap_properties u.coeff y F‖ ^ (2 * j) * squared_norm_sum_main_multivariable_approximation y ^ E
      = ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖swap_properties u.coeff y F‖ ^ (2 * j)) *
          (‖MvPolynomial.eval x A‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x ^ E) := by
        rw [is_integral_y, hn, norm_mul, norm_pow]
        ring
    _ ≤ ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖swap_properties u.coeff y F‖ ^ (2 * j)) *
          (c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1) ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (‖swap_properties u.coeff y F‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation q.1)) ^ j := by
        rw [eval_y_scaling, norm_mul, norm_pow, mul_pow (‖swap_properties u.coeff y F‖ ^ 2), ← pow_mul]
        ring
    _ ≤ c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (centralizer_extension * (squared_norm_sum_main_multivariable_approximation y * inner_product_of_up_maps_formula F)) ^ j := by
        gcongr
    _ = c * centralizer_extension ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (squared_norm_sum_main_multivariable_approximation y * inner_product_of_up_maps_formula F) ^ j := by
        rw [mul_pow]
        ring

private theorem real_inequality_arithmetic {m j δ n t E κ h_param_7 h_combined_bound_3 h_combined_real_bound w_real_bound real_bound_param h_combined_bound_2 a P b c q : ℝ} (hE : E = (n + 2) * m)
    (ht : t = (1 + δ) * m - j) (height_of_finite_family_nonneg : 0 ≤ t) (hj : 0 ≤ j) (left_kernel_of_one_minus_eps : h_combined_bound_2 ≤ h_combined_real_bound) (hS : h_combined_bound_2 = a + j * P - b)
    (hP : h_combined_bound_3 + h_param_7 ≤ c + 2 * P + q) (hg : h_param_7 ≤ w_real_bound) (hn : h_combined_bound_3 ≤ real_bound_param) :
    m * ((1 + δ) * h_param_7 - (n + 1 - δ) * h_combined_bound_3) - (-E * h_combined_bound_3 + j * (c + q) - 2 * a + 2 * b + κ) ≤
      2 * h_combined_real_bound + t * (w_real_bound + real_bound_param) - κ := by
  subst hE ht
  nlinarith [mul_le_mul_of_nonneg_left hP hj, mul_le_mul_of_nonneg_left (add_le_add hg hn) height_of_finite_family_nonneg]

theorem main_result_prop_chain_e_main_multivariable_approximation : circle_average_jensen_2 := by
  intro hL hD hG hC M n e m j C Z u A B δ c hA hB hm hj hcov hbound p hp hAB
  obtain ⟨centralizer_extension, hBc⟩ := u.compare
  have h_weighted_sum_bound_3 : ∀ p ∈ Z.cone_set, squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) * inner_product_of_up_maps_formula (fun a => Z.ratio_def (u.num a) u.e p) ≤
        centralizer_extension * (‖swap_properties u.coeff (u.evaluation_2 p) fun a => Z.ratio_def (u.num a) u.e p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) ∧
      ‖swap_properties u.coeff (u.evaluation_2 p) fun a => Z.ratio_def (u.num a) u.e p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ≤
        centralizer_extension * (squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) * inner_product_of_up_maps_formula fun a => Z.ratio_def (u.num a) u.e p) := hBc
  have hfr : C.matrix_submodule_retraction (u.evaluation_2 p) fun a => Z.ratio_def (u.num a) u.e p := u.frame p hp
  have hx0 : u.evaluation_2 p 0 = 1 := evaluation_at_zero_is_one u hp
  rw [map_mul] at hAB
  obtain ⟨hAx, hb_ne_zero⟩ := mul_ne_zero_iff.1 hAB
  have hnx : 0 < squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) := norm_pos_on_sphere hfr.1.1
  have hgp : 0 < inner_product_of_up_maps_formula (fun a => Z.ratio_def (u.num a) u.e p) := ((hG _ _).1 _).2.1.2 hfr.2.2
  have hnp : 0 < 1 + squared_norm_sum_main_multivariable_approximation p.1 := by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling p.1]
  have hc : 0 < c := by
    have h1 := hbound p hp
    have h2 : 0 < ‖MvPolynomial.eval (u.evaluation_2 p) A‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) ^ ((n + 2) * m) :=
      mul_pos (by positivity) (pow_pos hnx _)
    by_contra hc
    push Not at hc
    have : c * ‖MvPolynomial.eval (u.evaluation_2 p) B‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (pow_nonneg hnp.le _)
    linarith
  have h_proximity_pos : 0 < centralizer_extension := by
    have h1 := (h_weighted_sum_bound_3 p hp).1
    by_contra h
    push Not at h
    have : centralizer_extension * (‖swap_properties u.coeff (u.evaluation_2 p) fun a => Z.ratio_def (u.num a) u.e p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by positivity) hnp.le)
    linarith [mul_pos hnx hgp]
  set E := (n + 2) * m with hE
  set κ := c * centralizer_extension ^ j with hκ
  have kappa_pos : 0 < κ := mul_pos hc (pow_pos h_proximity_pos _)
  set A₁ := -(E : ℝ) * Real.log (squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p)) + j * (Real.log centralizer_extension + Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) -
    2 * Real.log ‖MvPolynomial.eval (u.evaluation_2 p) A‖ + 2 * Real.log ‖MvPolynomial.eval (u.evaluation_2 p) B‖ +
    Real.log κ with hA₁
  refine ⟨A₁ / m, ?_⟩
  intro X F hX hF h_log_height_nonneg_2 h_homogeneous_mul

  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (h_homogeneous_mul z hz).1.1
  have h_analytic_at_3 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
  have hFc : ContinuousOn F (closedBall 0 1) := hF.continuousOn
  have h_sphere_subset : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set S : ℂ → ℂ := fun z => MvPolynomial.eval (X z) A * swap_properties u.coeff (X z) (F z) ^ j /
    (MvPolynomial.eval (X z) B * X z 0 ^ E) with hS
  have hnum : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) A * swap_properties u.coeff (X z) (F z) ^ j)
      (closedBall 0 1) := fun z hz =>
    (mv_poly_analytic (hX z hz) A).mul ((analytic_at_composed_sum u.coeff (hX z hz) (hF z hz)).pow j)
  have hden : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) B * X z 0 ^ E) (closedBall 0 1) := fun z hz =>
    (mv_poly_analytic (hX z hz) B).mul
      ((((ContinuousLinearMap.proj 0 : complex_vector_main_multivariable_approximation (M + 1) →L[ℂ] ℂ).analyticAt _).comp (hX z hz)).pow E)
  have local_smoothness : MeromorphicOn S (closedBall 0 1) := fun z hz =>
    (hnum z hz).meromorphicAt.div (hden z hz).meromorphicAt
  have hP0 := norm_bound_transfer_main_multivariable_approximation hG hC u h_weighted_sum_bound_3 (y := X 0) (B := F 0) (h_homogeneous_mul 0 (by simp)) hp
    (by rw [h_log_height_nonneg_2, hx0, one_smul])
  rw [h_log_height_nonneg_2] at hP0
  have hg0 : 0 < inner_product_of_up_maps_formula (F 0) := ((hG _ _).1 _).2.1.2 (h_homogeneous_mul 0 (by simp)).2.2
  have h_ideal_neq : swap_properties u.coeff (u.evaluation_2 p) (F 0) ≠ 0 := by
    intro h0
    have := hP0.1
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at this
    linarith [mul_pos hnx hg0]
  have h_denom_witness : MvPolynomial.eval (X 0) B * X 0 0 ^ E ≠ 0 := by
    rw [h_log_height_nonneg_2, hx0, one_pow, mul_one]; exact hb_ne_zero
  have hS0 : AnalyticAt ℂ S 0 := (hnum 0 (by simp)).div (hden 0 (by simp)) h_denom_witness
  have h_s_ne_zero : S 0 ≠ 0 := by
    simp only [hS, h_log_height_nonneg_2]
    refine div_ne_zero (mul_ne_zero hAx (pow_ne_zero _ h_ideal_neq)) ?_
    rw [hx0, one_pow, mul_one]; exact hb_ne_zero
  set Φ : ℂ → ℝ := fun z => κ * (squared_norm_sum_main_multivariable_approximation (X z) * inner_product_of_up_maps_formula (F z)) ^ j / squared_norm_sum_main_multivariable_approximation (X z) ^ E with hΦ
  have norm_bound_3 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ^ 2 ≤ Φ z := by
    intro z hz
    have hnz : 0 < squared_norm_sum_main_multivariable_approximation (X z) := norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz)
    have h_cond : 0 < inner_product_of_up_maps_formula (F z) := ((hG _ _).1 _).2.1.2 (h_homogeneous_mul z hz).2.2
    have phi_nonneg : 0 ≤ Φ z := by positivity
    by_cases h_fiber_eq : MvPolynomial.eval (X z) B = 0
    · simp [hS, h_fiber_eq, phi_nonneg]
    obtain ⟨q, hq, fr_implies_property⟩ := hcov (X z) (h_homogeneous_mul z hz).1 h_fiber_eq
    have h_xz_ne_zero : X z 0 ≠ 0 := by
      intro h0; apply nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz; rw [fr_implies_property, h0, zero_smul]
    have quadratic_form_bound_by_rank := polynomial_norm_bound_global hG hC u hA hB hc.le h_weighted_sum_bound_3 hcov hbound (h_homogeneous_mul z hz) h_fiber_eq
    have finrank_pos_2 : 0 < ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
      have : MvPolynomial.eval (X z) B * X z 0 ^ E ≠ 0 := mul_ne_zero h_fiber_eq (pow_ne_zero _ h_xz_ne_zero)
      positivity
    simp only [hS, hΦ, norm_div, div_pow]
    rw [div_le_div_iff₀ finrank_pos_2 (pow_pos hnz _)]
    calc ‖MvPolynomial.eval (X z) A * swap_properties u.coeff (X z) (F z) ^ j‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (X z) ^ E
        = ‖MvPolynomial.eval (X z) A‖ ^ 2 * ‖swap_properties u.coeff (X z) (F z)‖ ^ (2 * j) * squared_norm_sum_main_multivariable_approximation (X z) ^ E := by
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ c * centralizer_extension ^ j * ‖MvPolynomial.eval (X z) B‖ ^ 2 * ‖X z 0‖ ^ (2 * E) * (squared_norm_sum_main_multivariable_approximation (X z) * inner_product_of_up_maps_formula (F z)) ^ j := quadratic_form_bound_by_rank
      _ = κ * (squared_norm_sum_main_multivariable_approximation (X z) * inner_product_of_up_maps_formula (F z)) ^ j * ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
          rw [hκ, norm_mul, norm_pow]; ring

  set finite_rel_sublattice : ℂ → ℝ := fun z => Real.log ‖S z‖ with h_finrank_le_s
  set option_bool_fin_pair_type : ℂ → ℝ := fun z => Real.log (inner_product_of_up_maps_formula (F z)) with h_indicator_sum
  set index_pair_type_circuit_complexity_encoding : ℂ → ℝ := fun z => Real.log (squared_norm_sum_main_multivariable_approximation (X z)) with struct_factor_bound_def
  have h_nonzero_on_ball : ∀ z ∈ closedBall (0 : ℂ) 1, S z ≠ 0 →
      2 * finite_rel_sublattice z ≤ Real.log κ + j * (index_pair_type_circuit_complexity_encoding z + option_bool_fin_pair_type z) - E * index_pair_type_circuit_complexity_encoding z := by
    intro z hz h_intro_47
    have hnz : 0 < squared_norm_sum_main_multivariable_approximation (X z) := norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz)
    have h_cond : 0 < inner_product_of_up_maps_formula (F z) := ((hG _ _).1 _).2.1.2 (h_homogeneous_mul z hz).2.2
    have h1 := Real.log_le_log (by positivity) (norm_bound_3 z hz)
    rw [Real.log_pow, hΦ, Real.log_div (by positivity) (by positivity), Real.log_mul kappa_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hnz.ne' h_cond.ne'] at h1
    simp only [h_finrank_le_s, struct_factor_bound_def, h_indicator_sum]
    push_cast at h1 ⊢
    linarith
  have continuous_on_closed_ball : ContinuousOn option_bool_fin_pair_type (closedBall 0 1) := fun z hz =>
    (continuous_map_B.continuousAt.comp_continuousWithinAt (hFc z hz)).log
      (((hG _ _).1 _).2.1.2 (h_homogeneous_mul z hz).2.2).ne'
  have h_continuous_on_2 : ContinuousOn index_pair_type_circuit_complexity_encoding (closedBall 0 1) := fun z hz =>
    (norm_continuity.continuousAt.comp_continuousWithinAt (h_analytic_at_3 z hz)).log (norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz)).ne'
  have h_circle_intbl : CircleIntegrable option_bool_fin_pair_type 0 1 := (continuous_on_closed_ball.mono h_sphere_subset).circleIntegrable zero_le_one
  have h_circle_integrable : CircleIntegrable index_pair_type_circuit_complexity_encoding 0 1 := (h_continuous_on_2.mono h_sphere_subset).circleIntegrable zero_le_one
  have h_circle_integrable_2 : CircleIntegrable finite_rel_sublattice 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => local_smoothness z (h_sphere_subset (by simpa using hz))
  have h_energy_eq : (fun z => weighted_log_potential δ 0 (X z) (F z)) = fun z => (1 + δ) * option_bool_fin_pair_type z - (n + 1 - δ) * index_pair_type_circuit_complexity_encoding z := by
    funext z; simp [weighted_log_potential, h_indicator_sum, struct_factor_bound_def]
  have circle_integrable_quad : CircleIntegrable (fun z => weighted_log_potential δ 0 (X z) (F z)) 0 1 := by
    rw [h_energy_eq]
    exact (ContinuousOn.sub (continuousOn_const.mul continuous_on_closed_ball) (continuousOn_const.mul h_continuous_on_2)).mono h_sphere_subset
      |>.circleIntegrable zero_le_one
  set t : ℝ := (1 + δ) * m - j with ht
  have height_of_finite_family_nonneg : 0 ≤ t := by rw [ht]; linarith
  have floor_log_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set R : ℂ → ℝ := fun z => (2 * finite_rel_sublattice z + t * (option_bool_fin_pair_type z + index_pair_type_circuit_complexity_encoding z) - Real.log κ) / m with hR
  have iR : CircleIntegrable R 0 1 := by
    have a1 : IntervalIntegrable (fun θ => finite_rel_sublattice (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_circle_integrable_2
    have a2 : IntervalIntegrable (fun θ => option_bool_fin_pair_type (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_circle_intbl
    have a3 : IntervalIntegrable (fun θ => index_pair_type_circuit_complexity_encoding (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_circle_integrable
    exact (((a1.const_mul 2).add ((a2.add a3).const_mul t)).sub intervalIntegrable_const).div_const m
  have h_eventually_bound : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), R z ≤ weighted_log_potential δ 0 (X z) (F z) := by
    have hH : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) (A * B)) (closedBall 0 1) := fun z hz =>
      mv_poly_analytic (hX z hz) _
    have h_alg_indep_apply : MvPolynomial.eval (X 0) (A * B) ≠ 0 := by rw [h_log_height_nonneg_2, map_mul]; exact mul_ne_zero hAx hb_ne_zero
    filter_upwards [analytic_nonvanishing_on_sphere hH h_alg_indep_apply, self_mem_codiscreteWithin (sphere (0 : ℂ) 1)] with z hz hzs
    have hzb : z ∈ closedBall (0 : ℂ) 1 := h_sphere_subset hzs
    rw [map_mul] at hz
    obtain ⟨h_det_eq, h_fiber_eq⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨q, hq, fr_implies_property⟩ := hcov (X z) (h_homogeneous_mul z hzb).1 h_fiber_eq
    have h_xz_ne_zero : X z 0 ≠ 0 := by
      intro h0; apply nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hzb; rw [fr_implies_property, h0, zero_smul]
    have hPz : swap_properties u.coeff (X z) (F z) ≠ 0 := by
      have hc1 := (norm_bound_transfer_main_multivariable_approximation hG hC u h_weighted_sum_bound_3 (h_homogeneous_mul z hzb) hq fr_implies_property).1
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at hc1
      linarith [mul_pos (norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hzb)) (((hG _ _).1 _).2.1.2 (h_homogeneous_mul z hzb).2.2)]
    have h_intro_47 : S z ≠ 0 :=
      div_ne_zero (mul_ne_zero h_det_eq (pow_ne_zero _ hPz)) (mul_ne_zero h_fiber_eq (pow_ne_zero _ h_xz_ne_zero))
    have h1 := h_nonzero_on_ball z hzb h_intro_47
    have h2 : weighted_log_potential δ 0 (X z) (F z) = (1 + δ) * option_bool_fin_pair_type z - (n + 1 - δ) * index_pair_type_circuit_complexity_encoding z := congrFun h_energy_eq z
    rw [h2, hR, div_le_iff₀ floor_log_pos]
    have h_height_pair_u_one : t * (option_bool_fin_pair_type z + index_pair_type_circuit_complexity_encoding z) = (1 + δ) * m * option_bool_fin_pair_type z + (1 + δ) * m * index_pair_type_circuit_complexity_encoding z - j * option_bool_fin_pair_type z - j * index_pair_type_circuit_complexity_encoding z := by
      rw [ht]; ring
    simp only [hE] at h1
    push_cast at h1
    linarith
  have h_sieve_weight := circle_average_monotonicity iR circle_integrable_quad h_eventually_bound
  have hR' : Real.circleAverage R 0 1 = (2 * Real.circleAverage finite_rel_sublattice 0 1 +
      t * (Real.circleAverage option_bool_fin_pair_type 0 1 + Real.circleAverage index_pair_type_circuit_complexity_encoding 0 1) - Real.log κ) / m :=
    circle_average_linearity h_circle_integrable_2 h_circle_intbl h_circle_integrable 2 t (Real.log κ) m
  have hnc : ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (X z)) (closedBall 0 1) := norm_continuity.comp_continuousOn h_analytic_at_3
  have alg_elem_in_bot_over_alg_closed : ContinuousOn (fun z => inner_product_of_up_maps_formula (F z)) (closedBall 0 1) := continuous_map_B.comp_continuousOn hFc
  have forall_degree_cond : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.mul ((hnc.mul alg_elem_in_bot_over_alg_closed).pow j)).div (hnc.pow E) fun z hz =>
      pow_ne_zero _ (norm_pos_on_sphere (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat z hz)).ne'
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn forall_degree_cond
  have h_exists_bound : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ≤ K := by
    refine ⟨max 1 K, fun z hz => ?_⟩
    by_cases h1 : ‖S z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h2 := norm_bound_3 z hz
      have h3 := (Real.le_norm_self (Φ z)).trans (hK z hz)
      nlinarith [le_max_right 1 K]
  have left_kernel_of_one_minus_eps : Real.log ‖S 0‖ ≤ Real.circleAverage finite_rel_sublattice 0 1 := jensen_inequality_log_meromorphic local_smoothness hS0 h_s_ne_zero h_exists_bound
  have h_gap_strict : index_pair_type_circuit_complexity_encoding 0 ≤ Real.circleAverage index_pair_type_circuit_complexity_encoding 0 1 := log_norm_subharmonic_inequality hL hD hG hX nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_thousand_le : option_bool_fin_pair_type 0 ≤ Real.circleAverage option_bool_fin_pair_type 0 1 :=
    log_determinant_subharmonic_inequality hL hD hG hF fun z hz => (h_homogeneous_mul z hz).2.2
  have h_factorization_bound : index_pair_type_circuit_complexity_encoding 0 = Real.log (squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p)) := by simp only [struct_factor_bound_def, h_log_height_nonneg_2]
  have log_norm_eq_x : Real.log ‖S 0‖ = Real.log ‖MvPolynomial.eval (u.evaluation_2 p) A‖ +
      j * Real.log ‖swap_properties u.coeff (u.evaluation_2 p) (F 0)‖ - Real.log ‖MvPolynomial.eval (u.evaluation_2 p) B‖ := by
    simp only [hS, h_log_height_nonneg_2, hx0, one_pow, mul_one]
    rw [norm_div, norm_mul, norm_pow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have log_norm_bound : Real.log (squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p)) + Real.log (inner_product_of_up_maps_formula (F 0)) ≤
      Real.log centralizer_extension + 2 * Real.log ‖swap_properties u.coeff (u.evaluation_2 p) (F 0)‖ + Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) := by
    have h1 := Real.log_le_log (mul_pos hnx hg0) hP0.1
    rw [Real.log_mul hnx.ne' hg0.ne', Real.log_mul h_proximity_pos.ne' (by positivity),
      Real.log_mul (by positivity) hnp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have energy_equality : weighted_log_potential δ 0 (u.evaluation_2 p) (F 0) = (1 + δ) * option_bool_fin_pair_type 0 - (n + 1 - δ) * index_pair_type_circuit_complexity_encoding 0 := by
    rw [← h_log_height_nonneg_2]; exact congrFun h_energy_eq 0
  have h_special_derivation : (E : ℝ) = (n + 2) * m := by simp only [hE]; push_cast; ring
  have key : m * ((1 + δ) * option_bool_fin_pair_type 0 - (n + 1 - δ) * index_pair_type_circuit_complexity_encoding 0) - A₁ ≤
      2 * Real.circleAverage finite_rel_sublattice 0 1 + t * (Real.circleAverage option_bool_fin_pair_type 0 1 + Real.circleAverage index_pair_type_circuit_complexity_encoding 0 1) -
        Real.log κ := by
    rw [hA₁, ← h_factorization_bound]
    rw [← h_factorization_bound] at log_norm_bound
    exact real_inequality_arithmetic h_special_derivation ht height_of_finite_family_nonneg (Nat.cast_nonneg j) left_kernel_of_one_minus_eps log_norm_eq_x log_norm_bound h_thousand_le h_gap_strict
  rw [energy_equality]
  calc (1 + δ) * option_bool_fin_pair_type 0 - (n + 1 - δ) * index_pair_type_circuit_complexity_encoding 0 - A₁ / m
      = (m * ((1 + δ) * option_bool_fin_pair_type 0 - (n + 1 - δ) * index_pair_type_circuit_complexity_encoding 0) - A₁) / m := by
        rw [sub_div, mul_div_cancel_left₀ _ floor_log_pos.ne']
    _ ≤ (2 * Real.circleAverage finite_rel_sublattice 0 1 + t * (Real.circleAverage option_bool_fin_pair_type 0 1 + Real.circleAverage index_pair_type_circuit_complexity_encoding 0 1) -
        Real.log κ) / m := div_le_div_of_nonneg_right key floor_log_pos.le
    _ = Real.circleAverage R 0 1 := hR'.symm
    _ ≤ _ := h_sieve_weight

end bounded_height_framework.main_multivariable_approximation
