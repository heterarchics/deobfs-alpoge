import Proofs.viscosity_solution_equiv

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation.matrix_smoothness

theorem cont_diff_matrix_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {c : E → Fin k → Fin k → ℂ} {U : Set E} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun y => (Matrix.of (c y)).det) U := by
  have he : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) U := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def]
  exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ => he (σ i) i).const_smul _

theorem cont_diff_matrix_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {c : E → Fin k → Fin k → ℂ} {U : Set E} (hc : ContDiffOn ℝ ∞ c U)
    (det_bound_divisibility : ∀ y ∈ U, (Matrix.of (c y)).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun y i j => (Matrix.of (c y))⁻¹ i j : E → Fin k → Fin k → ℂ) U := by
  have he : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) U := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((cont_diff_matrix_det hc).inv det_bound_divisibility).mul ?_
  have hu : ContDiffOn ℝ ∞ (fun y a b => (Matrix.of (c y)).updateRow j (Pi.single i 1) a b :
      E → Fin k → Fin k → ℂ) U := by
    refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    by_cases hab : a = j
    · subst hab
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hab, Matrix.of_apply]
      exact he a b
  exact cont_diff_matrix_det hu

theorem pos_def_locally_persistent {E : Type} [TopologicalSpace E] {k : ℕ} {c : E → Fin k → Fin k → ℂ} {y₀ : E}
    (hc : ContinuousAt c y₀) (star_self_adjoint_expression : ∀ y, (Matrix.of (c y)).IsHermitian) (h : (Matrix.of (c y₀)).PosDef) :
    ∀ᶠ y in 𝓝 y₀, (Matrix.of (c y)).PosDef := by
  have hF : Continuous fun p : (Fin k → Fin k → ℂ) × complex_vector_main_multivariable_approximation k =>
      (star p.2 ⬝ᵥ (Matrix.of p.1) *ᵥ p.2).re := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
    fun_prop
  have hK : IsCompact (sphere (0 : complex_vector_main_multivariable_approximation k) 1) := isCompact_sphere 0 1
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ y in 𝓝 y₀, ∀ v ∈ sphere (0 : complex_vector_main_multivariable_approximation k) 1,
      0 < (star v ⬝ᵥ (Matrix.of (c y)) *ᵥ v).re := by
    refine hK.eventually_forall_of_forall_eventually fun v ratio_le_sum_cross => ?_
    have cons_le_sum_pairs : v ≠ 0 := by
      intro cons_le_sum_pairs
      simp [cons_le_sum_pairs] at ratio_le_sum_cross
    have hpos : 0 < (star v ⬝ᵥ (Matrix.of (c y₀)) *ᵥ v).re :=
      (Complex.pos_iff.1 (h.dotProduct_mulVec_pos cons_le_sum_pairs)).1
    have hcont : ContinuousAt (fun p : E × complex_vector_main_multivariable_approximation k => (star p.2 ⬝ᵥ (Matrix.of (c p.1)) *ᵥ p.2).re)
        (y₀, v) :=
      hF.continuousAt.comp (f := fun p : E × complex_vector_main_multivariable_approximation k => (c p.1, p.2))
        ((hc.comp continuousAt_fst).prodMk continuousAt_snd)
    exact hcont.eventually (lt_mem_nhds hpos)
  filter_upwards [aeval_homogeneous_scaling_independence_valuation] with y hy
  refine PosDef.of_dotProduct_mulVec_pos (star_self_adjoint_expression y) fun x hx => ?_
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : complex_vector_main_multivariable_approximation k := ((‖x‖ : ℂ)⁻¹) • x with h_u_exists_2
  have hu : u ∈ sphere (0 : complex_vector_main_multivariable_approximation k) 1 := by
    rw [mem_sphere_zero_iff_norm, h_u_exists_2, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hnx, inv_mul_cancel₀ hnx.ne']
  have hxu : x = (‖x‖ : ℂ) • u := by
    rw [h_u_exists_2, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hnx.ne'), one_smul]
  have hasFDeriv_re_of_hasDerivAt := hy u hu
  have hasFDeriv_im_of_hasDerivAt : (star u ⬝ᵥ (Matrix.of (c y)) *ᵥ u).im = 0 :=
    (star_self_adjoint_expression y).im_star_dotProduct_mulVec_self u
  have heq : star x ⬝ᵥ (Matrix.of (c y)) *ᵥ x =
      ((‖x‖ ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ (Matrix.of (c y)) *ᵥ u) := by
    conv_lhs => rw [hxu]
    rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [heq, Complex.pos_iff]
  constructor
  · rw [Complex.re_ofReal_mul]
    positivity
  · rw [Complex.im_ofReal_mul, hasFDeriv_im_of_hasDerivAt, mul_zero]

theorem contdiff2_matrix_vec_dot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {G : E → Fin k → Fin k → ℂ} {η : E → complex_vector_main_multivariable_approximation k} {z : E} {n : WithTop ℕ∞} (hG : ContDiffAt ℝ n G z)
    (hη : ContDiffAt ℝ n η z) : ContDiffAt ℝ n (fun t => product_upper_set (Matrix.of (G t)) (η t)) z := by
  have const_fn_bound : ∀ i j, ContDiffAt ℝ n (fun t => G t i j) z := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hG i) j
  have h_eta_cont_diff : ∀ i, ContDiffAt ℝ n (fun t => η t i) z := fun i => contDiffAt_pi.1 hη i
  have hs : ∀ i, ContDiffAt ℝ n (fun t => star (η t i)) z := fun i =>
    Complex.conjCLE.contDiff.contDiffAt.comp z (h_eta_cont_diff i)
  simp only [product_upper_set, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  refine Complex.reCLM.contDiff.contDiffAt.comp z ?_
  exact ContDiffAt.sum fun i _ => (hs i).mul (ContDiffAt.sum fun j _ => (const_fn_bound i j).mul (h_eta_cont_diff j))

theorem norm_sq_smooth {k : ℕ} {n : WithTop ℕ∞} : ContDiff ℝ n (squared_norm_vector : complex_vector_main_multivariable_approximation k → ℝ) := by
  show ContDiff ℝ n (fun v : complex_vector_main_multivariable_approximation k => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

end bounded_height_framework_2.main_multivariable_approximation.matrix_smoothness
