import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.matrix_polynomial_tools.wronskian_determinant_ratio

variable {N k : ℕ}

def tangent_determinant (B : Fin k → complex_vector_main_multivariable_approximation N) : complex_vector_main_multivariable_approximation (Fintype.card (Fin k → Fin N)) :=
  fun m => reindexed_matrix_det B ((Fintype.equivFin (Fin k → Fin N)).symm m)

private lemma flatten_preserves_determinant (B : Fin k → complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (tangent_determinant B) = squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) := by
  unfold squared_norm_sum_main_multivariable_approximation tangent_determinant
  exact Equiv.sum_comp (Fintype.equivFin (Fin k → Fin N)).symm (fun α => ‖reindexed_matrix_det B α‖ ^ 2)

private lemma determinant_eq_zero_iff {ι : Type} [Fintype ι] (v : ι → ℂ) : squared_norm_sum_main_multivariable_approximation v = 0 ↔ v = 0 := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    funext i
    simpa using h i (Finset.mem_univ i)
  · rintro rfl i _
    simp

theorem flatten_ne_zero_iff_linear_independent (hG : weight_bound_properties) (B : Fin k → complex_vector_main_multivariable_approximation N) : tangent_determinant B ≠ 0 ↔ LinearIndependent ℂ B := by
  obtain ⟨h1, h2, -⟩ := (hG N k).1 B
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hg : 0 ≤ inner_product_of_up_maps_formula B := by
    have : 0 ≤ squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) := Finset.sum_nonneg fun _ _ => by positivity
    rw [← h1] at this
    exact (mul_nonneg_iff_of_pos_left hk).mp this
  rw [← h2, Ne, ← determinant_eq_zero_iff, flatten_preserves_determinant, ← h1, mul_eq_zero]
  constructor
  · intro h
    rcases lt_or_eq_of_le hg with hlt | heq
    · exact hlt
    · exact absurd (Or.inr heq.symm) h
  · rintro h (h0 | h0)
    · exact hk.ne' h0
    · exact h.ne' h0

private lemma analytic_matrix_minor {B : ℂ → Fin k → complex_vector_main_multivariable_approximation N} {z : ℂ} (hB : AnalyticAt ℂ B z) (α : Fin k → Fin N) :
    AnalyticAt ℂ (fun t => reindexed_matrix_det (B t) α) z := by
  have he : ∀ a i, AnalyticAt ℂ (fun t => B t a i) z := fun a i =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB a) i
  unfold reindexed_matrix_det
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine (Finset.univ.analyticAt_fun_sum fun σ _ => ?_)
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ => he _ _)

theorem analytic_flattened_family {B : ℂ → Fin k → complex_vector_main_multivariable_approximation N} {z : ℂ} (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun t => tangent_determinant (B t)) z :=
  analyticAt_pi_iff.mpr fun _ => analytic_matrix_minor hB _

theorem log_derivative_equals_wronskian_ratio (hL : second_derivative_axioms) (hG : weight_bound_properties) {B : ℂ → Fin k → complex_vector_main_multivariable_approximation N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hli : LinearIndependent ℂ (B z)) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (inner_product_of_up_maps_formula (B t))) z 1 = normalized_schur_complement (tangent_determinant (B z)) (deriv (fun t => tangent_determinant (B t)) z) := by
  set g := fun t => tangent_determinant (B t) with def_g_def
  have hga : AnalyticAt ℂ g z := analytic_flattened_family hB
  have h_cond : g z ≠ 0 := (flatten_ne_zero_iff_linear_independent hG _).mpr hli
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in 𝓝 z, g t ≠ 0 := hga.continuousAt.eventually_ne h_cond
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have heq : (fun t => Real.log (inner_product_of_up_maps_formula (B t))) =ᶠ[𝓝 z]
      fun t => Real.log (squared_norm_sum_main_multivariable_approximation (g t)) - Real.log k.factorial := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with t ht
    have h1 := ((hG N k).1 (B t)).1
    have hn : squared_norm_sum_main_multivariable_approximation (g t) ≠ 0 := fun h => ht ((determinant_eq_zero_iff _).mp h)
    rw [← Real.log_div hn hk, def_g_def]
    dsimp only
    rw [flatten_preserves_determinant, ← h1]
    field_simp
  have hsub : fderiv ℝ (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (g t)) - Real.log k.factorial) =
      fderiv ℝ (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (g t))) := funext fun x => fderiv_sub_const _
  have h_main_hypothesis : complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (inner_product_of_up_maps_formula (B t))) z 1 = complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (g t))) z 1 := by
    unfold complex_hessian_quadratic_form_main_multivariable_approximation
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq, hsub]
  have analytic_at_squared_norm : ContDiff ℝ 2 (fun w : complex_vector_main_multivariable_approximation (Fintype.card (Fin k → Fin N)) => squared_norm_sum_main_multivariable_approximation w) := by
    unfold squared_norm_sum_main_multivariable_approximation
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hnz : squared_norm_sum_main_multivariable_approximation (g z) ≠ 0 := fun h => h_cond ((determinant_eq_zero_iff _).mp h)
  have hcd : ContDiffAt ℝ 2 (fun w : complex_vector_main_multivariable_approximation (Fintype.card (Fin k → Fin N)) => Real.log (squared_norm_sum_main_multivariable_approximation w)) (g z) :=
    (Real.contDiffAt_log.mpr hnz).comp (g z) analytic_at_squared_norm.contDiffAt
  rw [h_main_hypothesis]
  have hchain := hL.2.1 ℂ (complex_vector_main_multivariable_approximation (Fintype.card (Fin k → Fin N))) (fun w => Real.log (squared_norm_sum_main_multivariable_approximation w)) g z 1 hcd hga
  exact hchain.trans ((((hG _ 0).2 (g z) h_cond).2 (deriv g z)).1)

private lemma dependent_family_determinant_ratio {B B' : Fin k → complex_vector_main_multivariable_approximation N} (h : ∀ a, B' a ∈ Submodule.span ℂ (Set.range B)) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ, ∀ β, reindexed_matrix_det B' β = M.det * reindexed_matrix_det B β := by
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h a)
  refine ⟨Matrix.of M, fun β => ?_⟩
  unfold reindexed_matrix_det
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp [Matrix.mul_apply, ← hM a, Finset.sum_apply]

theorem wronskian_ratio_invariant_under_change_of_basis (hG : weight_bound_properties) {B B' : ℂ → Fin k → complex_vector_main_multivariable_approximation N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hB' : AnalyticAt ℂ B' z) (hli : LinearIndependent ℂ (B z)) (h_ring_extension : LinearIndependent ℂ (B' z))
    (h_deformation : ∀ᶠ t in 𝓝 z, ∀ a, B' t a ∈ Submodule.span ℂ (Set.range (B t))) :
    normalized_schur_complement (tangent_determinant (B z)) (deriv (fun t => tangent_determinant (B t)) z) =
      normalized_schur_complement (tangent_determinant (B' z)) (deriv (fun t => tangent_determinant (B' t)) z) := by
  set g := fun t => tangent_determinant (B t) with def_g_def
  set g' := fun t => tangent_determinant (B' t) with def_g_prime
  have hga : AnalyticAt ℂ g z := analytic_flattened_family hB
  have h_cond : g z ≠ 0 := (flatten_ne_zero_iff_linear_independent hG _).mpr hli
  have g_prime_ne_zero : g' z ≠ 0 := (flatten_ne_zero_iff_linear_independent hG _).mpr h_ring_extension
  obtain ⟨m, hm0⟩ := Function.ne_iff.mp h_cond
  have hm : g z m ≠ 0 := by simpa using hm0
  have preservation : AnalyticAt ℂ (fun t => g t m) z := analytic_matrix_minor hB _
  have h_analytic_minor : AnalyticAt ℂ (fun t => g' t m) z := analytic_matrix_minor hB' _
  set r := fun t => g' t m / g t m with h_r_def
  have hra : AnalyticAt ℂ r z := h_analytic_minor.div preservation hm
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in 𝓝 z, g t m ≠ 0 := preservation.continuousAt.eventually_ne hm
  have h_estimate_2 : g' =ᶠ[𝓝 z] fun t => r t • g t := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, h_deformation] with t ht hs
    obtain ⟨M, hM⟩ := dependent_family_determinant_ratio hs
    have det_bound_divisibility : M.det = r t := by
      have h0 := hM ((Fintype.equivFin _).symm m)
      rw [h_r_def]
      dsimp only
      rw [eq_div_iff ht]
      exact h0.symm
    funext β
    simp only [Pi.smul_apply, smul_eq_mul, def_g_def, def_g_prime, tangent_determinant]
    rw [hM, det_bound_divisibility]
  have hd : deriv g' z = r z • deriv g z + deriv r z • g z := by
    rw [h_estimate_2.deriv_eq]
    exact deriv_fun_smul hra.differentiableAt hga.differentiableAt
  have hz : g' z = r z • g z := h_estimate_2.eq_of_nhds
  have h_log_deriv_eq_2 : r z ≠ 0 := by
    intro h0
    apply g_prime_ne_zero
    rw [hz, h0, zero_smul]
  show normalized_schur_complement (g z) (deriv g z) = normalized_schur_complement (g' z) (deriv g' z)
  rw [hd, hz]
  exact ((((hG _ 0).2 (g z) h_cond).2 (deriv g z)).2.2.2 (r z) (deriv r z) h_log_deriv_eq_2).symm

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.matrix_polynomial_tools.wronskian_determinant_ratio
