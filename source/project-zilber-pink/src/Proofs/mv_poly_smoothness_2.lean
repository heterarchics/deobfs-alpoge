module
public import Proofs.generic_smoothness_properties
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul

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

private theorem poly_root_local_uniqueness {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s₀ : Fin d → ℂ) (y₀ : ℂ) (hsep : (F.map (MvPolynomial.eval s₀)).Separable)
    (bounded_integral_power_and_root : eval_poly_at_point_gaussian_theta_transformations F s₀ y₀ = 0) :
    ∃ W ∈ 𝓝 (s₀, y₀), ∀ p ∈ W, ∀ q ∈ W, p.1 = q.1 → eval_poly_at_point_gaussian_theta_transformations F p.1 p.2 = 0 →
      eval_poly_at_point_gaussian_theta_transformations F q.1 q.2 = 0 → p = q := by
  set G := fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2 with h_zero_2
  set Ψ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p => (p.1, G p)
  have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
    ((poly_of_mv_poly_cont_diff (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  set L := (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ G (s₀, y₀))
  have hΨ : HasFDerivAt Ψ L (s₀, y₀) := hasFDerivAt_fst.prodMk hG
  have homogeneous_poly_deriv_at_zero : (F.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) bounded_integral_power_and_root
  have l_injective_x : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hw
    have hu : u = 0 := congrArg Prod.fst hw
    subst hu
    have h2 : fderiv ℂ G (s₀, y₀) (0, t) = 0 := congrArg Prod.snd hw
    rw [h_zero_2, poly_of_mv_poly_fderiv] at h2
    simp [(mul_eq_zero.1 h2).resolve_right homogeneous_poly_deriv_at_zero]
  let e := ((L : (Fin d → ℂ) × ℂ →ₗ[ℂ] (Fin d → ℂ) × ℂ).linearEquivOfInjective l_injective_x
    rfl).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) = L :=
    ContinuousLinearMap.ext fun _ => rfl
  have hc : ContDiff ℂ 1 Ψ := contDiff_fst.prodMk (poly_of_mv_poly_cont_diff F)
  have hs : HasStrictFDerivAt Ψ (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) (s₀, y₀) :=
    hc.contDiffAt.hasStrictFDerivAt' (he ▸ hΨ) one_ne_zero
  refine ⟨(hs.toOpenPartialHomeomorph Ψ).source,
    (hs.toOpenPartialHomeomorph Ψ).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    fun p hp q hq h1 hp0 zero_character_bounded_denominator => (hs.toOpenPartialHomeomorph Ψ).injOn hp hq ?_⟩
  show Ψ p = Ψ q
  exact Prod.ext h1 (hp0.trans zero_character_bounded_denominator.symm)

public theorem local_parametrization_property_result : local_parametrization_property_gaussian_theta_transformations := by
  intro ι _ P h d 𝒢 hpres E _ _ _ hdim Φ V w₀ hV hw₀ hΦ hinj one_point_weighted_sum_probabilistic_independence_bounds hdisc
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
    simp only [add_apply, smul_apply, Prod.mk_zero_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply,
      boolean_component_weight, h_supported_2, map_zero, smul_eq_mul, mul_zero, add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  have hle : Module.finrank ℂ E ≤ d := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) h_c_injective
  let e := ((c' : E →ₗ[ℂ] Fin d → ℂ).linearEquivOfInjective h_c_injective
    (by simp only [Module.finrank_fin_fun]; omega)).toContinuousLinearEquiv
  have he : (e : E →L[ℂ] Fin d → ℂ) = c' := ContinuousLinearMap.ext fun _ => rfl
  have hermitian_matrix_eq : ContDiffAt ℂ 1 c w₀ := h_analytic_at_2.contDiffAt.comp w₀ phi_cont_diff
  have hcs : HasStrictFDerivAt c (e : E →L[ℂ] Fin d → ℂ) w₀ :=
    hermitian_matrix_eq.hasStrictFDerivAt' (he ▸ hc') one_ne_zero
  obtain ⟨W, hW, h_unique⟩ := poly_root_local_uniqueness 𝒢.eqn s₀ y₀ (hsep _ hdisc) (hF _ (one_point_weighted_sum_probabilistic_independence_bounds w₀ hw₀))
  set U := V ∩ (fun w => (c w, σ w)) ⁻¹' W
  have hU : U ∈ 𝓝 w₀ := inter_mem hVn (hgd.continuousAt.preimage_mem_nhds hW)
  have hN : c '' U ∈ 𝓝 s₀ := by
    rw [← hcs.map_nhds_eq_of_equiv]
    exact image_mem_map hU
  have hxd : ContinuousAt (fun x : ι → ℂ => eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound) (Φ w₀) :=
    ((mv_polynomial_cont_diff (n := 1) 𝒢.p_adic_norm_bound).continuous.comp h_analytic_at_2.continuous).continuousAt
  refine ⟨((fun x => (𝒢.coord_change_map x, eval x 𝒢.sep)) ⁻¹' W ∩ 𝒢.coord_change_map ⁻¹' (c '' U)) ∩
      {x | eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0},
    inter_mem (inter_mem
      ((h_analytic_at_2.continuous.prodMk h_cont_diff_5.continuous).continuousAt.preimage_mem_nhds hW)
      (h_analytic_at_2.continuous.continuousAt.preimage_mem_nhds hN)) (hxd.eventually_ne hdisc), ?_⟩
  rintro x ⟨h_is_integral_18, ⟨hxW, h_alpha_coord_eq⟩, hxd⟩
  obtain ⟨w, ⟨hwV, hz_2⟩, h_aeval_eq_submodule⟩ := h_alpha_coord_eq
  have hpq := h_unique _ hxW _ hz_2 h_aeval_eq_submodule.symm (hF x h_is_integral_18) (hF _ (one_point_weighted_sum_probabilistic_independence_bounds w hwV))
  have hs : eval x 𝒢.sep = eval (Φ w) 𝒢.sep := congrArg Prod.snd hpq
  have h_mem_ideal_2 : 𝒢.coord_change_map (Φ w) = 𝒢.coord_change_map x := h_aeval_eq_submodule
  refine ⟨w, hwV, funext fun i => ?_⟩
  have e1 := (hnum x h_is_integral_18 hxd).2 i
  have e2 := (hnum (Φ w) (one_point_weighted_sum_probabilistic_independence_bounds w hwV) (h_mem_ideal_2 ▸ hxd)).2 i
  rw [h_mem_ideal_2, ← hs, ← e1] at e2
  exact mul_left_cancel₀ hxd e2

end bounded_height_framework.gaussian_theta_transformations
