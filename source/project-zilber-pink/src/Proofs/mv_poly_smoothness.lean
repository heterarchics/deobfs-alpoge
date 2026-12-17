module
public import Proofs.generic_fiber_geometry
public import Proofs.gaussian_theta_nullstellensatz
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial Filter Topology

private theorem mv_polynomial_cont_diff {σ : Type} [Fintype σ] {n : WithTop ℕ∞}
    (p : MvPolynomial σ ℂ) : ContDiff ℂ n (fun x : σ → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem poly_of_mv_poly_eval_sum {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    eval_poly_at_point_gaussian_theta_transformations F s y = ∑ i ∈ Finset.range (F.natDegree + 1), eval s (F.coeff i) * y ^ i := by
  unfold eval_poly_at_point_gaussian_theta_transformations
  rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem poly_of_mv_poly_cont_diff {d : ℕ} {n : WithTop ℕ∞}
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2) := by
  simp_rw [poly_of_mv_poly_eval_sum]
  exact ContDiff.sum fun i _ => ((mv_polynomial_cont_diff _).comp contDiff_fst).mul (contDiff_snd.pow i)

private theorem poly_of_mv_poly_fderiv {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y t : ℂ) :
    fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2) (s, y) (0, t) =
      t * (F.map (MvPolynomial.eval s)).derivative.eval y := by
  have hF : HasFDerivAt (fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2)
      (fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2) (s, y)) (s, y) :=
    ((poly_of_mv_poly_cont_diff (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  have hl : HasDerivAt (fun z : ℂ => (s, z)) ((0 : Fin d → ℂ), (1 : ℂ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
  have h2 : HasDerivAt ((fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2) ∘ fun z => (s, z))
      ((F.map (MvPolynomial.eval s)).derivative.eval y) y := by
    simpa only [Function.comp_def, eval_poly_at_point_gaussian_theta_transformations] using
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s)) y
  have h1 := (hF.comp_hasDerivAt y hl).unique h2
  have ht : ((0 : Fin d → ℂ), t) = t • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
  rw [ht, map_smul, smul_eq_mul, h1]

private theorem noether_normalization_finite_dim_bound {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} (𝒢 : coordinate_change_data ι d) (hpres : 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E) (hV : IsOpen V) (hw₀ : w₀ ∈ V)
    (hΦ : ContDiffOn ℂ 1 Φ V) (hinj : Function.Injective (fderiv ℂ Φ w₀))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) (hdisc : eval (𝒢.coord_change_map (Φ w₀)) 𝒢.p_adic_norm_bound ≠ 0) :
    Module.finrank ℂ E ≤ d := by
  obtain ⟨-, -, -, -, -, hF, hnum, -, hsep⟩ := hpres
  have hVn : V ∈ 𝓝 w₀ := hV.mem_nhds hw₀
  have h_analytic_at_2 : ContDiff ℂ 1 𝒢.coord_change_map := contDiff_pi.2 fun j => mv_polynomial_cont_diff (𝒢.coord j)
  have h_cont_diff_5 : ContDiff ℂ 1 (fun x : ι → ℂ => eval x 𝒢.sep) := mv_polynomial_cont_diff _
  have phi_cont_diff : ContDiffAt ℂ 1 Φ w₀ := hΦ.contDiffAt hVn
  have h_nat_degree_le_2 : HasFDerivAt Φ (fderiv ℂ Φ w₀) w₀ := (phi_cont_diff.differentiableAt one_ne_zero).hasFDerivAt
  set Φ' := fderiv ℂ Φ w₀
  set c : E → Fin d → ℂ := fun w => 𝒢.coord_change_map (Φ w)
  set σ : E → ℂ := fun w => eval (Φ w) 𝒢.sep
  set s₀ := 𝒢.coord_change_map (Φ w₀)
  set y₀ := eval (Φ w₀) 𝒢.sep
  have hc' : HasFDerivAt c ((fderiv ℂ 𝒢.coord_change_map (Φ w₀)).comp Φ') w₀ :=
    ((h_analytic_at_2.differentiable one_ne_zero _).hasFDerivAt).comp w₀ h_nat_degree_le_2
  set c' := (fderiv ℂ 𝒢.coord_change_map (Φ w₀)).comp Φ'
  have hσ' : HasFDerivAt σ ((fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ') w₀ :=
    ((h_cont_diff_5.differentiable one_ne_zero _).hasFDerivAt).comp w₀ h_nat_degree_le_2
  set σ' := (fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ'
  have hgd : HasFDerivAt (fun w => (c w, σ w)) (c'.prod σ') w₀ := hc'.prodMk hσ'
  have h_c_injective : Function.Injective c' := by
    rw [injective_iff_map_eq_zero]
    intro v boolean_component_weight
    set G := fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn p.1 p.2 with h_zero_2
    have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
      ((poly_of_mv_poly_cont_diff (n := 1) 𝒢.eqn).differentiable one_ne_zero _).hasFDerivAt
    have h1 := hG.comp w₀ hgd
    have h0 : HasFDerivAt (G ∘ fun w => (c w, σ w)) (0 : E →L[ℂ] ℂ) w₀ :=
      (hasFDerivAt_const (0 : ℂ) w₀).congr_of_eventuallyEq
        (eventually_of_mem hVn fun w hw => hF _ (one_point_weighted_sum_probabilistic_independence_bounds w hw))
    have h2 := congrArg (fun L : E →L[ℂ] ℂ => L v) (h1.unique h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, boolean_component_weight,
      zero_apply] at h2
    rw [h_zero_2, poly_of_mv_poly_fderiv] at h2
    have homogeneous_poly_deriv_at_zero : (𝒢.eqn.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
      (hsep _ hdisc).eval₂_derivative_ne_zero (RingHom.id ℂ) (hF _ (one_point_weighted_sum_probabilistic_independence_bounds w₀ hw₀))
    have h_supported_2 : σ' v = 0 := (mul_eq_zero.1 h2).resolve_right homogeneous_poly_deriv_at_zero
    apply hinj
    rw [map_zero]
    funext i
    set lie_subalgebra_carrier_condition := fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) p.1 p.2
    have coeff_zero_ne : HasFDerivAt lie_subalgebra_carrier_condition (fderiv ℂ lie_subalgebra_carrier_condition (s₀, y₀)) (s₀, y₀) :=
      ((poly_of_mv_poly_cont_diff (n := 1) (𝒢.index_zero_index_type_constructors_3 i)).differentiable one_ne_zero _).hasFDerivAt
    have hR := coeff_zero_ne.comp w₀ hgd
    have hD : HasFDerivAt (fun w => eval (c w) 𝒢.p_adic_norm_bound)
        ((fderiv ℂ (fun s : Fin d → ℂ => eval s 𝒢.p_adic_norm_bound) s₀).comp c') w₀ :=
      (((mv_polynomial_cont_diff (n := 1) 𝒢.p_adic_norm_bound).differentiable one_ne_zero _).hasFDerivAt).comp
        w₀ hc'
    have hL := hD.mul (hasFDerivAt_pi'.1 h_nat_degree_le_2 i)
    have heq : (fun w => eval (c w) 𝒢.p_adic_norm_bound * Φ w i) =ᶠ[𝓝 w₀] fun w => lie_subalgebra_carrier_condition (c w, σ w) := by
      filter_upwards [hD.continuousAt.eventually_ne hdisc, hVn] with w h_wd_eq hwV
      exact (hnum _ (one_point_weighted_sum_probabilistic_independence_bounds w hwV) h_wd_eq).2 i
    have h3 := congrArg (fun L : E →L[ℂ] ℂ => L v) ((hL.congr_of_eventuallyEq heq.symm).unique hR)
    simp only [add_apply, smul_apply, Prod.mk_zero_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, boolean_component_weight, h_supported_2, map_zero, smul_eq_mul, mul_zero,
      add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) h_c_injective

public theorem dimension_bound_from_local_parametrization_gaussian_theta_transformations_2 : dimension_bound_from_local_parametrization_gaussian_theta_transformations_3 := by
  intro ι _ P h d 𝒢 hP hpres E _ _ _ Φ V w₀ hV hw₀ hΦ hinj one_point_weighted_sum_probabilistic_independence_bounds hcov
  have hfc : ContinuousOn (fderiv ℂ Φ) V := hΦ.continuousOn_fderiv_of_isOpen hV le_rfl
  have hU : V ∩ {w | Function.Injective (fderiv ℂ Φ w)} ∈ 𝓝 w₀ :=
    inter_mem (hV.mem_nhds hw₀) ((hfc.continuousAt (hV.mem_nhds hw₀)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hinj))
  obtain ⟨O, hO, hsub⟩ := hcov _ hU
  obtain ⟨x, h_x_ne_zero, h_is_integral_18, hxd⟩ := mem_closure_iff_nhds.1
    (zero_locus_density_property_instance ι P h d 𝒢 hP hpres (one_point_weighted_sum_probabilistic_independence_bounds w₀ hw₀)) O hO
  obtain ⟨w, ⟨hwV, hw_mem⟩, rfl⟩ := hsub ⟨h_is_integral_18, h_x_ne_zero⟩
  exact noether_normalization_finite_dim_bound 𝒢 hpres Φ V w hV hwV hΦ hw_mem one_point_weighted_sum_probabilistic_independence_bounds hxd

end bounded_height_framework.gaussian_theta_transformations
