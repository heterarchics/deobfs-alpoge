module
public import Proofs.galois_descent_chain
import Proofs.gauss_summability_theta_2

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MeasureTheory gaussian_integral_analysis

variable {g : ℕ}

private lemma norm_mul_sq_ennreal (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

private lemma norm_sq_mul_ennreal (f d : ℂ) :
    ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 = (‖f * d‖₊ : ENNReal) ^ 2 := by
  rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
    ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

private lemma fderiv_det_normsq {X : (Fin g → ℂ) → Fin g → ℂ} {u : Fin g → ℂ}
    (hX : DifferentiableAt ℂ X u) :
    ((fderiv ℂ X u).restrictScalars ℝ).det = Complex.normSq
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det := by
  have hdx : ∀ j, DifferentiableAt ℂ (fun v => X v j) u := differentiableAt_pi.1 hX
  have h_fderiv_pi : fderiv ℂ X u = ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => X v j) u :=
    fderiv_pi hdx
  rw [real_determinant_of_complex_linear_map, h_fderiv_pi]
  rfl

theorem main_result_constant_density_prerequisites : constant_density_height_formula_conjunction := by
  intro h_product_bound_4 hCA hm_applied cone_element_from_finset h_sigma_8 g M hM L _ F _ _ ρ s τ σ ε m c cone_satisfaction_2 h_delta_bound_7 hc
  obtain ⟨m', hle, hypothesis_name, hcoeff, eventually_near_zero⟩ := cone_element_from_finset g M hM L F ρ h_delta_bound_7 m
  have h_jacobian_eq : twisted_jacobian_determinant_eval hM m s τ σ ε = twisted_jacobian_determinant_eval hM m' s τ σ ε := by
    funext z
    simp only [twisted_jacobian_determinant_eval, hypothesis_name, hcoeff]
  have hc' : ∀ᵐ z, twisted_jacobian_determinant_eval hM m' s τ σ ε z = c := by rwa [← h_jacobian_eq]
  rw [h_sigma_8 g L _ m m' hle hypothesis_name hcoeff s]
  obtain ⟨U, X, H, hU, h_product_bound_3, hX, hH, h_diff_determinant, h_cone_admissibility, h_degree_bound_40⟩ :=
    hm_applied g M hM L F ρ s τ σ ε m' cone_satisfaction_2 eventually_near_zero
  have hτ : symmetric_positive_definite_complex_matrix τ := cone_satisfaction_2.1
  set P := shifted_box_set τ (M : ℝ) with h_p_def_4
  have hA : MeasurableSet P := (h_product_bound_4 g τ M hτ).1
  have u_maximal : MeasurableSet (U ∩ P) := hU.measurableSet.inter hA
  have H_product_rule : ∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
    filter_upwards [h_diff_determinant, hc'] with u hd hcu hu
    rw [hd hu, hcu]
  have h_volume_eq : volume (U ∩ P) = volume P := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    calc volume P ≤ volume (U ∩ P ∪ P \ U) := measure_mono fun u hu => by
          by_cases h : u ∈ U
          · exact Or.inl ⟨h, hu⟩
          · exact Or.inr ⟨hu, h⟩
      _ ≤ volume (U ∩ P) + volume (P \ U) := measure_union_le _ _
      _ = volume (U ∩ P) := by rw [h_product_bound_3, add_zero]
  refine le_antisymm ?_ ?_
  ·
    have hae : ∀ᵐ u ∂(volume.restrict (U ∩ P)),
        (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
      filter_upwards [ae_restrict_mem u_maximal, ae_restrict_of_ae H_product_rule] with u hu hpu
      rw [norm_mul_sq_ennreal, hpu hu.1]
    calc m'.embedding_weight_integral s
        ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono h_cone_admissibility
      _ ≤ ∫⁻ u in U ∩ P, (‖(Matrix.of fun j k : Fin g =>
            fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
            (‖H u‖₊ : ENNReal) ^ 2 :=
          hCA g U P X H hU hA hX hH.continuousOn
      _ = ∫⁻ _ in U ∩ P, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ P) := setLIntegral_const _ _
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume P := by rw [h_volume_eq]
  ·
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    set N := toMeasurable volume {u | ¬ (u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c)} with hN
    have valuation_bound_submodule : volume N = 0 := by
      rw [hN, measure_toMeasurable]
      exact H_product_rule
    set S := (U ∩ P) \ N with hS
    have local_smoothness : MeasurableSet S := u_maximal.diff (measurableSet_toMeasurable _ _)
    have h_mem_u_and_eq : ∀ u ∈ S, u ∈ U ∧ H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
      intro u hu
      refine ⟨hu.1.1, ?_⟩
      by_contra h
      exact hu.2 (subset_toMeasurable _ _ fun h' => h (h' hu.1.1))
    have h_deriv_continuous_2 : ∀ u ∈ S, DifferentiableAt ℂ X u := fun u hu =>
      hX.differentiableAt (hU.mem_nhds (h_mem_u_and_eq u hu).1)
    have hfd : ∀ u ∈ S, HasFDerivWithinAt X ((fderiv ℂ X u).restrictScalars ℝ) S u :=
      fun u hu => ((h_deriv_continuous_2 u hu).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have h_det_ne_zero_17 : ∀ u ∈ S, ((fderiv ℂ X u).restrictScalars ℝ).det ≠ 0 := by
      intro u hu h0
      rw [fderiv_det_normsq (h_deriv_continuous_2 u hu), Complex.normSq_eq_zero] at h0
      have hg := (h_mem_u_and_eq u hu).2
      rw [h0, mul_zero] at hg
      exact hc0 hg.symm
    have h_vol_eq : volume S = volume P := by
      rw [hS, measure_sdiff_null valuation_bound_submodule, h_volume_eq]
    have hlhs : ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 * volume S := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun local_smoothness fun u hu => ?_
      rw [fderiv_det_normsq (h_deriv_continuous_2 u hu), norm_sq_mul_ennreal, (h_mem_u_and_eq u hu).2]
    let incl : ∀ z : Fin g → ℂ, {u // u ∈ S ∧ X u = z} → {u // u ∈ U ∩ P ∧ X u = z} :=
      fun z u => ⟨u.1, u.2.1.1, u.2.2⟩
    have hincl : ∀ z, Function.Injective (incl z) := by
      intro z u u' h
      have h' : (incl z u).1 = (incl z u').1 := congrArg Subtype.val h
      exact Subtype.ext h'
    calc (‖c‖₊ : ENNReal) ^ 2 * volume P
        = ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
          (‖H u‖₊ : ENNReal) ^ 2 := by rw [hlhs, h_vol_eq]
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ S ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          change_of_variables_inequality_gaussian_integral_analysis volume local_smoothness hfd h_det_ne_zero_17 _
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono fun z =>
            ENNReal.tsum_comp_le_tsum_of_injective (hincl z) fun u => (‖H u.1‖₊ : ENNReal) ^ 2
      _ ≤ m'.embedding_weight_integral s := lintegral_mono_ae h_degree_bound_40

end bounded_height_framework_2.gaussian_theta_transformations
