import Proofs.viscosity_solution_equiv
import Proofs.dual_basis_analytic_cone
import Proofs.mv_poly_chain_rule
import Proofs.cauchy_taylor_estimate

noncomputable section

open Metric Complex Set Filter Topology MeasureTheory bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.divided_slopes_chain_rule

namespace bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

private def nonvanishing_extension (L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N) (V : ℂ → complex_vector_main_multivariable_approximation N) (z : ℂ) : complex_vector_main_multivariable_approximation (n + 1) :=
  fun a => L z a ⬝ᵥ V z

private theorem analytic_dot_product_matrix_vector {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} {V : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ}
    (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z) : AnalyticAt ℂ (nonvanishing_extension L V) z := by
  rw [analyticAt_pi_iff]
  intro a
  have h_analytic_on_ball : AnalyticAt ℂ (fun w => L w a) z := analyticAt_pi_iff.1 hL a
  simp only [nonvanishing_extension, dotProduct]
  have h := Finset.analyticAt_sum (f := fun i w => L w a i * V w i) Finset.univ
    (fun i _ => (analyticAt_pi_iff.1 h_analytic_on_ball i).mul (analyticAt_pi_iff.1 hV i))
  convert h using 1
  ext w
  simp

private theorem derivative_dot_product_matrix_vector {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} {V : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    HasDerivAt (nonvanishing_extension L V) (fun a => deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z) z := by
  rw [hasDerivAt_pi]
  intro a
  have h_analytic_on_ball : HasDerivAt (fun w => L w a) (deriv L z a) z := hasDerivAt_pi.1 hL.hasDerivAt a
  have hV' := hV.hasDerivAt
  simp only [nonvanishing_extension, dotProduct]
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h1 : HasDerivAt (fun w => L w a i) (deriv L z a i) z := hasDerivAt_pi.1 h_analytic_on_ball i
  have h2 : HasDerivAt (fun w => V w i) (deriv V z i) z := hasDerivAt_pi.1 hV' i
  convert h1.mul h2 using 1

private theorem norm_bound_dot_product_derivative {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} {V : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    ‖deriv (nonvanishing_extension L V) z‖ ≤ N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by
  rw [(derivative_dot_product_matrix_vector hL hV).deriv]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  calc ‖deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z‖
      ≤ ‖deriv L z a ⬝ᵥ V z‖ + ‖L z a ⬝ᵥ deriv V z‖ := norm_add_le _ _
    _ ≤ N * ‖deriv L z a‖ * ‖V z‖ + N * ‖L z a‖ * ‖deriv V z‖ :=
        add_le_add (smooth_approximation_tools_2.divided_slopes_chain_rule.dual_basis_analytic_cone.norm_star_dot_product_bound _ _)
          (smooth_approximation_tools_2.divided_slopes_chain_rule.dual_basis_analytic_cone.norm_star_dot_product_bound _ _)
    _ ≤ N * ‖deriv L z‖ * ‖V z‖ + N * ‖L z‖ * ‖deriv V z‖ := by
        gcongr
        · exact norm_le_pi_norm (deriv L z) a
        · exact norm_le_pi_norm (L z) a
    _ = N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by ring

private theorem analytic_composition_with_scaled_dot_product {E : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation N}
    {X V : ℂ → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} {s z : ℂ}
    (hX : AnalyticAt ℂ X z) (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z)
    (hE : AnalyticAt ℂ E (X z, L z, s • nonvanishing_extension L V z)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, p.1 • nonvanishing_extension L V p.2)) (s, z) := by
  have norm_inv_two_complex_le_one : AnalyticAt ℂ (fun p : ℂ × ℂ => nonvanishing_extension L V p.2) (s, z) :=
    AnalyticAt.comp (g := nonvanishing_extension L V) (f := fun p : ℂ × ℂ => p.2) (analytic_dot_product_matrix_vector hL hV) analyticAt_snd
  have hX2 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (s, z) := hX.comp analyticAt_snd
  have hL2 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (s, z) := hL.comp analyticAt_snd
  have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • nonvanishing_extension L V p.2)) (s, z) :=
    hX2.prod (hL2.prod (analyticAt_fst.smul norm_inv_two_complex_le_one))
  exact AnalyticAt.comp (g := E) (f := fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • nonvanishing_extension L V p.2)) hE hg

private theorem norm_bound_composition_derivative {E : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation N}
    {X V : ℂ → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} {s z : ℂ}
    (hX : DifferentiableAt ℂ X z) (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z)
    (hE : DifferentiableAt ℂ E (X z, L z, s • nonvanishing_extension L V z)) :
    ‖deriv (fun w => E (X w, L w, s • nonvanishing_extension L V w)) z‖ ≤
      ‖fderiv ℂ E (X z, L z, s • nonvanishing_extension L V z)‖ * (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (nonvanishing_extension L V) z‖) := by
  have hc := derivative_dot_product_matrix_vector hL hV
  have hg : HasDerivAt (fun w => (X w, L w, s • nonvanishing_extension L V w))
      (deriv X z, deriv L z, s • deriv (nonvanishing_extension L V) z) z :=
    hX.hasDerivAt.prodMk (hL.hasDerivAt.prodMk (hc.differentiableAt.hasDerivAt.const_smul s))
  have h := hE.hasFDerivAt.comp_hasDerivAt z hg
  rw [show deriv (fun w => E (X w, L w, s • nonvanishing_extension L V w)) z = _ from h.deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  simp only [Prod.norm_def, norm_smul]
  refine max_le ?_ (max_le ?_ ?_)
  · have := norm_nonneg (deriv L z); have := norm_nonneg (deriv (nonvanishing_extension L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv (nonvanishing_extension L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv L z); linarith


private theorem has_deriv_at_dot_product {k : ℕ} {f g : ℂ → complex_vector_main_multivariable_approximation k} {f' g' : complex_vector_main_multivariable_approximation k} {z : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w => f w ⬝ᵥ g w) (f' ⬝ᵥ g z + f z ⬝ᵥ g') z := by
  have hf' := hasDerivAt_pi.1 hf
  have hg' := hasDerivAt_pi.1 hg
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf' i).mul (hg' i))
  simpa [dotProduct, Finset.sum_add_distrib] using this

private theorem cone_retraction_derivative (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} {B L : Fin (n + 1) → complex_vector_main_multivariable_approximation N} {ρ : ℝ}
    {E : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation N} {V : complex_vector_main_multivariable_approximation N}
    (h_deformation : ∀ V, C.busemann_retraction_structure y V → V ∈ Submodule.span ℂ (Set.range B))
    (h_matrix_identity_2 : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (h_e_eq_zero : E (y, L, 0) = y)
    (hE : ∀ v ∈ closedBall (0 : complex_vector_main_multivariable_approximation (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.cone_set ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a) (hV : C.busemann_retraction_structure y V) :
    deriv (fun s : ℂ => E (y, L, s • fun a => L a ⬝ᵥ V)) 0 = V := by
  have hd : DifferentiableAt ℂ E (y, L, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have has_deriv_at_smul_single : HasDerivAt (fun s : ℂ => ((y, L, s • fun a => L a ⬝ᵥ V) :
      complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1)))
      ((0 : complex_vector_main_multivariable_approximation N), (0 : Fin (n + 1) → complex_vector_main_multivariable_approximation N), fun a => L a ⬝ᵥ V) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (fun a => L a ⬝ᵥ V)
  have hd' : HasFDerivAt E (fderiv ℂ E (y, L, 0)) (y, L, (0 : ℂ) • fun a => L a ⬝ᵥ V) := by
    simpa using hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt (0 : ℂ) has_deriv_at_smul_single
  refine h.deriv.trans ?_
  rw [smooth_approximation_tools_2.divided_slopes_chain_rule.dual_basis_analytic_cone.fderiv_of_cone_map_at_zero C h_deformation h_matrix_identity_2 hρ h_e_eq_zero hE]
  exact (smooth_approximation_tools_2.divided_slopes_chain_rule.dual_basis_analytic_cone.dual_basis_expansion_dual_basis_analytic_cone h_matrix_identity_2 (h_deformation V hV)).symm

private theorem cone_retraction_parametric_derivative (C : Cone N n) {X V : ℂ → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N}
    {B : Fin (n + 1) → complex_vector_main_multivariable_approximation N} {ρ : ℝ} {E : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation N}
    (hX : AnalyticAt ℂ X 0) (hL : AnalyticAt ℂ L 0) (hV : AnalyticAt ℂ V 0) (hV0 : V 0 = 0)
    (htan : ∀ᶠ z in 𝓝 0, C.busemann_retraction_structure (X z) (V z)) (deriv_integrable : ∀ᶠ z in 𝓝 0, E (X z, L z, 0) = X z)
    (h_deformation : ∀ V, C.busemann_retraction_structure (X 0) V → V ∈ Submodule.span ℂ (Set.range B))
    (h_matrix_identity_2 : ∀ a b, L 0 a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (h_e_eq_zero : E (X 0, L 0, 0) = X 0)
    (hE : ∀ v ∈ closedBall (0 : complex_vector_main_multivariable_approximation (n + 1)) ρ, AnalyticAt ℂ E (X 0, L 0, v) ∧ E (X 0, L 0, v) ∈ C.cone_set ∧
      ∀ a, L 0 a ⬝ᵥ (E (X 0, L 0, v) - X 0) = v a) (t : ℂ) :
    deriv (fun z => E (X z, L z, t • nonvanishing_extension L V z)) 0 = deriv X 0 + t • deriv V 0 := by
  have hd : DifferentiableAt ℂ E (X 0, L 0, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have hX' := hX.differentiableAt.hasDerivAt
  have hL' := hL.differentiableAt.hasDerivAt
  have hV' := hV.differentiableAt.hasDerivAt
  have hc : HasDerivAt (nonvanishing_extension L V) (fun a => L 0 a ⬝ᵥ deriv V 0) 0 := by
    refine hasDerivAt_pi.2 fun a => ?_
    have h := has_deriv_at_dot_product (hasDerivAt_pi.1 hL' a) hV'
    simpa [nonvanishing_extension, hV0] using h
  have hc0 : nonvanishing_extension L V 0 = 0 := by funext a; simp [nonvanishing_extension, hV0]
  have h1 : fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0) = deriv X 0 := by
    have hg : HasDerivAt (fun z => ((X z, L z, (0 : complex_vector_main_multivariable_approximation (n + 1))) :
        complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1))) (deriv X 0, deriv L 0, 0) 0 :=
      hX'.prodMk (hL'.prodMk (hasDerivAt_const _ _))
    have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hg
    have h2 : HasDerivAt X (fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0)) 0 :=
      h.congr_of_eventuallyEq (by filter_upwards [deriv_integrable] with z hz; exact hz.symm)
    exact h2.unique hX'
  have busemann_retraction_2 : C.busemann_retraction_structure (X 0) (deriv V 0) := by
    intro j
    have hgr : HasDerivAt (fun z => braid_vector (C.eqn j) (X z))
        (fun i => ∑ k, MvPolynomial.eval (X 0) (MvPolynomial.pderiv k (MvPolynomial.pderiv i (C.eqn j))) *
          deriv X 0 k) 0 :=
      hasDerivAt_pi.2 fun i => smooth_approximation_tools_2.divided_slopes_chain_rule.chain_rule_polynomial_eval.chain_rule_mv_polynomial_eval_chain_rule_polynomial_eval _ hX'
    have h := has_deriv_at_dot_product hgr hV'
    rw [hV0, dotProduct_zero, zero_add] at h
    have h0 : HasDerivAt (fun z => braid_vector (C.eqn j) (X z) ⬝ᵥ V z) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [htan] with z hz; exact hz j)
    exact h.unique h0
  have h3 : fderiv ℂ E (X 0, L 0, 0) (0, 0, fun a => L 0 a ⬝ᵥ deriv V 0) = deriv V 0 := by
    rw [smooth_approximation_tools_2.divided_slopes_chain_rule.dual_basis_analytic_cone.fderiv_of_cone_map_at_zero C h_deformation h_matrix_identity_2 hρ h_e_eq_zero hE]
    exact (smooth_approximation_tools_2.divided_slopes_chain_rule.dual_basis_analytic_cone.dual_basis_expansion_dual_basis_analytic_cone h_matrix_identity_2 (h_deformation _ busemann_retraction_2)).symm
  have hg : HasDerivAt (fun z => ((X z, L z, t • nonvanishing_extension L V z) :
      complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1)))
      (deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) 0 :=
    hX'.prodMk (hL'.prodMk (hc.const_smul t))
  have h_k_exists : HasFDerivAt E (fderiv ℂ E (X 0, L 0, 0)) (X 0, L 0, t • nonvanishing_extension L V 0) := by
    rw [hc0, smul_zero]; exact hd.hasFDerivAt
  have h := h_k_exists.comp_hasDerivAt (0 : ℂ) hg
  refine h.deriv.trans ?_
  have hsplit : ((deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) :
      complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1)) =
      (deriv X 0, deriv L 0, 0) + t • ((0 : complex_vector_main_multivariable_approximation N), (0 : Fin (n + 1) → complex_vector_main_multivariable_approximation N),
        fun a => L 0 a ⬝ᵥ deriv V 0) := by
    simp
  rw [hsplit, map_add, map_smul, h1, h3]


private theorem cone_frame_norm_bounds {C : Cone N n} {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} (h : C.bounded_orthonormal_frame T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.matrix_submodule_retraction (X z) (Fin.cons (X z) (B z)) ∧ ‖X z‖ ≤ max T (N * T) ∧ 1 ≤ max T (N * T) * ‖X z‖ ∧
      ‖(Fin.cons (X z) (B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)‖ ≤ max T (N * T) ∧ ‖L z‖ ≤ max T (N * T) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) b = if a = b then 1 else 0 := by
  obtain ⟨hfr, hX, hB, hL⟩ := h
  obtain ⟨hfz, det_nonzero_2⟩ := hfr z hz
  have h_xc_apply := hX.2.1 z hz
  have h_fiber_eq := hB.2.1 z hz
  have ps_eq_z := hL.2.1 z hz
  have hT : 0 ≤ T := (norm_nonneg _).trans h_xc_apply
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using det_nonzero_2 0 0
  have h2 : (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := by
    have := dual_basis_analytic_cone.norm_star_dot_product_bound (L z 0) (X z)
    rwa [h1, norm_one] at this
  have h3 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans ps_eq_z
  refine ⟨hfz, h_xc_apply.trans (le_max_left _ _), ?_, ?_, ps_eq_z.trans (le_max_left _ _), det_nonzero_2⟩
  · calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h2
      _ ≤ N * T * ‖X z‖ := by gcongr
      _ ≤ max T (N * T) * ‖X z‖ := by gcongr; exact le_max_right _ _
  · refine (pi_norm_le_iff_of_nonneg (hT.trans (le_max_left _ _))).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h_xc_apply.trans (le_max_left _ _)
    · simpa using ((norm_le_pi_norm (B z) j).trans h_fiber_eq).trans (le_max_left _ _)

private theorem deriv_sq_integrable_on_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {f : ℂ → E} (hf : analytic_bounded_on_unit_ball T f) : IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall 0 1) :=
    (hf.1.deriv.continuousOn.norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem integral_deriv_squared_bound {E₁ E₂ E₃ E₄ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    [CompleteSpace E₃] [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] {f : ℂ → E₄} {X : ℂ → E₁} {L : ℂ → E₂} {V : ℂ → E₃}
    {T c : ℝ} (hX : analytic_bounded_on_unit_ball T X) (hL : analytic_bounded_on_unit_ball T L) (hV : analytic_bounded_on_unit_ball T V)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ ≤ c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ c ^ 2 * (9 * T) := by
  have iX := deriv_sq_integrable_on_ball hX
  have iL := deriv_sq_integrable_on_ball hL
  have W_to_V_ring_hom := deriv_sq_integrable_on_ball hV
  have h_integrable_deriv : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := iX.add iL
  have hsum : IntegrableOn (fun z => c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)))
      (ball 0 1) := ((iX.add iL).add W_to_V_ring_hom).const_mul 3 |>.const_mul (c ^ 2)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) hsum ?_
        refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
        have h := hf z hz
        have h0 : 0 ≤ ‖deriv f z‖ := norm_nonneg _
        have hx := norm_nonneg (deriv X z)
        have hl := norm_nonneg (deriv L z)
        have boolean_component_weight := norm_nonneg (deriv V z)
        calc ‖deriv f z‖ ^ 2 ≤ (c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ h0 h 2
          _ ≤ _ := by
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
            nlinarith [sq_nonneg (‖deriv X z‖ - ‖deriv L z‖), sq_nonneg (‖deriv X z‖ - ‖deriv V z‖),
              sq_nonneg (‖deriv L z‖ - ‖deriv V z‖)]
    _ = c ^ 2 * (3 * ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
          ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2)) := by
        rw [integral_const_mul, integral_const_mul]
        congr 2
        rw [integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2)
          (g := fun z => ‖deriv V z‖ ^ 2) h_integrable_deriv W_to_V_ring_hom,
          integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2)
          (g := fun z => ‖deriv L z‖ ^ 2) iX iL]
    _ ≤ c ^ 2 * (9 * T) := by
        have := hX.2.2
        have := hL.2.2
        have := hV.2.2
        have hs : ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
            ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2) * 3 ≤ 9 * T := by linarith
        have := sq_nonneg c
        nlinarith

theorem derivation_extension_implies_cone_approximation_main_multivariable_approximation_2 : divided_slopes_chain_rule := by
  intro hcone eventually_near_zero N n C T
  obtain ⟨ρ, hρ, E, hE⟩ := eventually_near_zero N n C (max T (N * T))
  obtain ⟨ε, hε, M₀, M₁, h_continuous_bound, hM₁, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := dual_basis_analytic_cone.analytic_uniform_bounds_on_cone C (E := E)
    fun y B L hB h1 h2 h3 h4 hd v boolean_component_weight => ((hE y B L hB h1 h2 h3 h4 hd).2 v boolean_component_weight).1
  have h_meet_step : (0 : ℝ) < N * T ^ 2 + 1 := by positivity
  set r : ℝ := ρ / (2 * (N * T ^ 2 + 1)) with h_r_def
  have hr : 0 < r := by positivity
  set K : ℝ := M₁ * (1 + r * N * |T|) with h_k_def
  have hK : 0 ≤ K := by positivity
  refine ⟨r, hr, 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) + (8 * K / r ^ 3) ^ 2 * (9 * |T|),
    fun X B L V hF h_decomp_component hV0 htan => ?_⟩
  have complex_sign_to_zmod2 := fun z (hz : z ∈ closedBall (0 : ℂ) 1) => cone_frame_norm_bounds hF hz
  have hT : 0 ≤ T := (norm_nonneg _).trans (hF.2.1.2.1 0 (mem_closedBall_self zero_le_one))
  have last_component_3 : |T| = T := abs_of_nonneg hT
  have h_analytic_at := hF.2.1.1
  have h_analytic_on_ball := hF.2.2.2.1
  have main_result_instance_witt_vector_weight_filtration := h_decomp_component.1
  have hcb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖nonvanishing_extension L V z‖ ≤ N * T * T := fun z hz =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      (dual_basis_analytic_cone.norm_star_dot_product_bound (L z a) (V z)).trans (by
        gcongr
        · exact (norm_le_pi_norm (L z) a).trans (hF.2.2.2.2.1 z hz)
        · exact h_decomp_component.2.1 z hz)
  have h_j_bound_5 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1, ‖s • nonvanishing_extension L V z‖ ≤ ρ := by
    intro s hs z hz
    rw [norm_smul]
    have hs' : ‖s‖ ≤ 2 * r := by simpa using hs
    have radius_bound_3 : 2 * r * (N * T * T) ≤ ρ := by
      rw [h_r_def, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hρ.le, sq_nonneg T]
    calc ‖s‖ * ‖nonvanishing_extension L V z‖ ≤ 2 * r * (N * T * T) :=
          mul_le_mul hs' (hcb z hz) (norm_nonneg _) (by positivity)
      _ ≤ ρ := radius_bound_3
  have existence_special_eigenvector : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ E (X z, L z, s • nonvanishing_extension L V z) ∧ ‖E (X z, L z, s • nonvanishing_extension L V z)‖ ≤ M₀ ∧
        ‖fderiv ℂ E (X z, L z, s • nonvanishing_extension L V z)‖ ≤ M₁ := by
    intro s hs z hz
    obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := complex_sign_to_zmod2 z hz
    exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ _ _ _ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy (h_j_bound_5 s hs z hz) _ (by rw [dist_self]; exact hε.le)
  obtain ⟨W, R, applied, h_bound_53, hR⟩ := cauchy_coefficients_taylor.taylor_remainder_estimate (F := fun s z => E (X z, L z, s • nonvanishing_extension L V z)) hr
    (fun s hs z hz => analytic_composition_with_scaled_dot_product (h_analytic_at z hz) (h_analytic_on_ball z hz) (main_result_instance_witt_vector_weight_filtration z hz) (existence_special_eigenvector s hs z hz).1)
    (fun s hs z hz => (existence_special_eigenvector s (closedBall_subset_closedBall (by linarith) hs) z hz).2.1)
  have h_closed_ball_bound := fun z (hz : z ∈ closedBall (0 : ℂ) 1) =>
    hE _ _ _ (complex_sign_to_zmod2 z hz).1 (complex_sign_to_zmod2 z hz).2.1 (complex_sign_to_zmod2 z hz).2.2.1 (complex_sign_to_zmod2 z hz).2.2.2.1 (complex_sign_to_zmod2 z hz).2.2.2.2.1
      (complex_sign_to_zmod2 z hz).2.2.2.2.2
  have h_busemann_retraction : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ U, C.busemann_retraction_structure (X z) U →
      U ∈ Submodule.span ℂ (Set.range (Fin.cons (X z) (B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) := fun z hz =>
    ((hcone N n C).2.2 (X z) (complex_sign_to_zmod2 z hz).1.1).2.2.1 _ (complex_sign_to_zmod2 z hz).1
  have hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, (0 : ℂ) • nonvanishing_extension L V z) = X z := fun z hz => by
    rw [zero_smul]; exact (h_closed_ball_bound z hz).1
  have spectrum_map_composition_2 : ∀ z ∈ closedBall (0 : ℂ) 1, deriv (fun s : ℂ => E (X z, L z, s • nonvanishing_extension L V z)) 0 = V z :=
    fun z hz => cone_retraction_derivative C (h_busemann_retraction z hz) (complex_sign_to_zmod2 z hz).2.2.2.2.2 hρ (h_closed_ball_bound z hz).1 (h_closed_ball_bound z hz).2
      (htan z hz)
  have homogeneous_poly_deriv_at_zero : ∀ z ∈ ball (0 : ℂ) 1, ∀ s ∈ closedBall (0 : ℂ) r,
      ‖deriv (fun w => E (X w, L w, s • nonvanishing_extension L V w)) z‖ ≤
        K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
    intro z hz s hs
    have hz' := ball_subset_closedBall hz
    have pfaffian_as_determinant_of_submatrix : s ∈ closedBall (0 : ℂ) (2 * r) := closedBall_subset_closedBall (by linarith) hs
    have hs' : ‖s‖ ≤ r := by simpa using hs
    have h1 := norm_bound_composition_derivative (E := E) (s := s) (h_analytic_at z hz').differentiableAt (h_analytic_on_ball z hz').differentiableAt
      (main_result_instance_witt_vector_weight_filtration z hz').differentiableAt (existence_special_eigenvector s pfaffian_as_determinant_of_submatrix z hz').1.differentiableAt
    have h2 := norm_bound_dot_product_derivative (h_analytic_on_ball z hz').differentiableAt (main_result_instance_witt_vector_weight_filtration z hz').differentiableAt
    have ps_eq_z : ‖L z‖ ≤ T := hF.2.2.2.2.1 z hz'
    have h_norm_bound_2 : ‖V z‖ ≤ T := h_decomp_component.2.1 z hz'
    have hx := norm_nonneg (deriv X z)
    have hl := norm_nonneg (deriv L z)
    have boolean_component_weight := norm_nonneg (deriv V z)
    have h3 : ‖deriv (nonvanishing_extension L V) z‖ ≤ N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      refine h2.trans ?_
      have : ‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖ ≤ T * (‖deriv L z‖ + ‖deriv V z‖) := by nlinarith
      calc (N : ℝ) * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) ≤ N * (T * (‖deriv L z‖ + ‖deriv V z‖)) := by
            gcongr
        _ = _ := by ring
    have h4 : ‖s‖ * ‖deriv (nonvanishing_extension L V) z‖ ≤ r * N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      calc ‖s‖ * ‖deriv (nonvanishing_extension L V) z‖ ≤ r * (N * T * (‖deriv L z‖ + ‖deriv V z‖)) :=
            mul_le_mul hs' h3 (norm_nonneg _) hr.le
        _ = _ := by ring
    have rnt_nonneg : 0 ≤ r * N * T := by positivity
    calc ‖deriv (fun w => E (X w, L w, s • nonvanishing_extension L V w)) z‖
        ≤ ‖fderiv ℂ E (X z, L z, s • nonvanishing_extension L V z)‖ *
          (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (nonvanishing_extension L V) z‖) := h1
      _ ≤ M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖)) := by
          gcongr
          exact (existence_special_eigenvector s pfaffian_as_determinant_of_submatrix z hz').2.2
      _ ≤ K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
          rw [h_k_def, last_component_3]
          calc M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖))
              ≤ M₁ * ((1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hM₁
            _ = M₁ * (1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by ring
  have h_ball_bound_3 : ∀ c : ℝ, 0 ≤ c → 0 ≤ c ^ 2 * (9 * |T|) := fun c _ => by positivity
  have h_nonneg_ratio : 0 ≤ 4 * M₀ / r ^ 2 := by positivity
  have h_entropy_bound_3 : 0 ≤ 8 * M₀ / r ^ 3 := by positivity
  have h_vanishing_lift := h_ball_bound_3 (4 * K / r ^ 2) (by positivity)
  have h_scaled_degree_bound := h_ball_bound_3 (8 * K / r ^ 3) (by positivity)
  have hW' : 4 * M₀ / r ^ 2 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  have hR' : 8 * M₀ / r ^ 3 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  refine ⟨fun s z => E (X z, L z, s • nonvanishing_extension L V z), fun t ht z hz => ⟨analytic_composition_with_scaled_dot_product (h_analytic_at z hz) (h_analytic_on_ball z hz) (main_result_instance_witt_vector_weight_filtration z hz)
      (existence_special_eigenvector t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz).1, ?_⟩,
    W, R, ⟨applied, fun z hz => (h_bound_53 z hz).trans hW', ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := complex_sign_to_zmod2 z hz
    exact ((hE _ _ _ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy).2 _ (by
      simpa using h_j_bound_5 t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz)).2.1
  · have := integral_deriv_squared_bound (f := W) (c := 4 * K / r ^ 2) hF.2.1 hF.2.2.2 h_decomp_component fun z hz => by
      have := (hR 0 (mem_ball_self hr)).2.2 z hz _ (homogeneous_poly_deriv_at_zero z hz)
      calc ‖deriv W z‖ ≤ 4 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 2 := this.1
        _ = _ := by ring
    rw [← last_component_3] at this
    linarith
  obtain ⟨h_main_apply, h_witness_14, h_has_fderiv⟩ := hR t ht
  refine ⟨⟨h_main_apply, fun z hz => (h_witness_14 z hz).1.trans hR', ?_⟩, fun z hz => ?_, ?_, ?_⟩
  · have := integral_deriv_squared_bound (f := R t) (c := 8 * K / r ^ 3) hF.2.1 hF.2.2.2 h_decomp_component fun z hz => by
      have := h_has_fderiv z hz _ (homogeneous_poly_deriv_at_zero z hz)
      calc ‖deriv (R t) z‖ ≤ 8 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 3 := this.2
        _ = _ := by ring
    rw [← last_component_3] at this
    linarith
  · have := (h_witness_14 z hz).2
    rw [hF0 z hz, spectrum_map_composition_2 z hz] at this
    exact this
  · have h0 : nonvanishing_extension L V 0 = 0 := by
      funext a
      simp [nonvanishing_extension, hV0]
    simp only [h0, smul_zero]
    exact (h_closed_ball_bound 0 (mem_closedBall_self zero_le_one)).1
  · have h0 := mem_closedBall_self (zero_le_one : (0 : ℝ) ≤ 1) (x := (0 : ℂ))
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := closedBall_mem_nhds 0 one_pos
    exact cone_retraction_parametric_derivative C (h_analytic_at 0 h0) (h_analytic_on_ball 0 h0) (main_result_instance_witt_vector_weight_filtration 0 h0) hV0
      (Filter.mem_of_superset hnhds fun z hz => htan z hz)
      (Filter.mem_of_superset hnhds fun z hz => (h_closed_ball_bound z hz).1) (h_busemann_retraction 0 h0) (complex_sign_to_zmod2 0 h0).2.2.2.2.2 hρ
      (h_closed_ball_bound 0 h0).1 (h_closed_ball_bound 0 h0).2 t

end bounded_height_framework.main_multivariable_approximation
