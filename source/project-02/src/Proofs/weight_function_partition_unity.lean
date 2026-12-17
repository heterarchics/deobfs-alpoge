import Proofs.injective_cofinite_map
import Proofs.local_section_smoothness
import Proofs.integral_section_cong

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.derivative_map_closure
open discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type}

private theorem weight_function_via_norm_ratio {V : structure_with_polynomial_data Y 1} {x : Y → A →ₐ[ℂ] ℂ} {ψ : A}
    (hp : ∀ z ∈ V.Ω, V.p z 0 = x z ψ) (hi : InjOn x V.Ω) (hc : (x '' V.Ω)ᶜ.Finite) (a : A) (D : ℂ[X]) :
    winding_number_integral ψ a D = V.top_val fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2 := by
  have e : winding_number_integral ψ a D = ∫⁻ ξ : lifting_data_valuation_ring_axioms 1, ∑' w : adjoin_element_of_sequence ψ (ξ 0), ‖w.1 a / D.eval (ξ 0)‖ₑ ^ 2 :=
    ((volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      fun T => ∑' w : adjoin_element_of_sequence ψ T, ‖w.1 a / D.eval T‖ₑ ^ 2).symm
  rw [e]
  refine lintegral_congr_ae ?_
  have hN : volume ((fun w _ => w ψ : (A →ₐ[ℂ] ℂ) → lifting_data_valuation_ring_axioms 1) '' (x '' V.Ω)ᶜ) = 0 := (hc.image _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  have hb : BijOn x (V.fiber_of_p ξ) (adjoin_element_of_sequence ψ (ξ 0)) := by
    refine ⟨fun z hz => (hp z hz.1).symm.trans (congrFun hz.2 0), hi.mono inter_subset_left, fun w hw => ?_⟩
    have hw' : (fun _ => w ψ) = ξ := funext fun i => by rw [Subsingleton.elim i 0]; exact hw
    obtain ⟨z, hz, rfl⟩ : w ∈ x '' V.Ω := by_contra fun h => hξ ⟨w, h, hw'⟩
    exact ⟨z, ⟨hz, funext fun i => by rw [Subsingleton.elim i 0, hp z hz]; exact hw⟩, rfl⟩
  rw [← (hb.equiv x).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [show x z ψ = ξ 0 from hb.mapsTo z.2]
  rfl

private theorem fderiv_det_equals_deriv_fin1 {F : lifting_data_valuation_ring_axioms 1 → ℂ} {t : ℂ} (hF : DifferentiableAt ℂ F fun _ => t) :
    (fderiv ℂ (fun ξ (_ : Fin 1) => F ξ) fun _ => t).det = deriv (fun s => F fun _ => s) t := by
  have h₁ : HasFDerivAt (fun ξ (_ : Fin 1) => F ξ) (ContinuousLinearMap.pi fun _ => fderiv ℂ F fun _ => t) fun _ => t :=
    hasFDerivAt_pi.2 fun _ => hF.hasFDerivAt
  have h₂ : HasDerivAt (fun s => F fun _ => s) (fderiv ℂ F (fun _ => t) fun _ => 1) t :=
    hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun _ => hasDerivAt_id t)
  rw [h₁.fderiv, h₂.deriv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_unique,
    LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
  congr 1
  ext i
  simp [Subsingleton.elim i default]

variable [TopologicalSpace Y] {U : structure_with_polynomial_data Y 1} {x : Y → A →ₐ[ℂ] ℂ} {φ : A}

private theorem cover_has_partition_of_unity : U.degree_d_covering id 1 :=
  ⟨fun _ _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, trivial, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩, fun z _ => encard_singleton z⟩

private theorem injective_cofinite_map_structure.algebraic_independent_cons (H : injective_cofinite_map_structure φ U x) {ψ : A} (hψ : ψ.1.order < 0) :
    U.Indep (fun (_ : Fin 1) z => x z ψ) fun _ => 1 := by
  intro Q hQ
  have ev : ∀ t : ℂ, (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]).eval t = MvPolynomial.eval (fun _ => t) Q := fun t => by
    rw [← coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hq : (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]) ≠ 0 := fun h => hQ <| MvPolynomial.funext fun ξ => by
    rw [show ξ = fun _ => ξ 0 from funext fun i => by rw [Subsingleton.elim i 0], ← ev, h, eval_zero, map_zero]
  obtain ⟨z, hz, h⟩ := H.exists_ne_zero _ (aeval_nonzero_for_negative_order hψ hq)
  exact ⟨z, hz, one_ne_zero, by simpa only [div_one, ← ev, ← alg_hom_aeval_eval_discriminant_fiber_algebra] using h⟩

def local_section_existence_derivative_map_closure (U : structure_with_polynomial_data Y 1) (σ : Y → lifting_data_valuation_ring_axioms 1 → Y) : Prop :=
  ∀ z ∈ U.Ω, ∃ O, U.local_section O (σ z) ∧ U.p z ∈ O ∧ σ z (U.p z) = z

theorem injective_cofinite_map_structure.weight_function_derivative_formula (L : entropy_admissibility) (H : injective_cofinite_map_structure φ U x) {σ : Y → lifting_data_valuation_ring_axioms 1 → Y} (hσ : local_section_existence_derivative_map_closure U σ)
    {ψ : A} (hψ : ψ.1.order < 0) (a : A) {D : ℂ[X]} (hD : D ≠ 0) : winding_number_integral ψ a D =
      U.top_val fun z => ‖deriv (fun s => x (σ z fun _ => s) ψ) (U.p z 0) * (x z a / D.eval (x z ψ))‖ₑ ^ 2 := by
  have hU := H.prime_homogeneous_ideal_from_evaluation
  obtain ⟨V, J, hV, hp⟩ := (L.local_chart_refinement_2 1 Y U _ hU (H.weakly_differentiable_of_norm_bounded (aeval ψ D))
    (H.exists_ne_zero _ (aeval_nonzero_for_negative_order hψ hD))).2 _ _ (fun _ => H.weakly_differentiable_of_norm_bounded ψ) (submodule_generation_predicate.regular_constant_function 1)
      (H.algebraic_independent_cons hψ)
  simp only [div_one, alg_hom_aeval_eval_discriminant_fiber_algebra] at hp
  have hVU : V.Ω ⊆ U.Ω := submodule_generation_predicate.refinement_domain_subset hV
  have hc : ∀ y : A, ContinuousOn (fun z => x z y) V.Ω := fun y =>
    ((L.lintegral_tsum_ite_eq_change_of_vars 1 Y U hU.1).2.2.2.2.2.1 _ (H.weakly_differentiable_of_norm_bounded y).1).mono hVU
  have hfin : (x '' V.Ω)ᶜ.Finite := by
    obtain ⟨-, ⟨z₀, hz₀⟩, ⟨h, hh, sym_implies, -⟩, -⟩ := hV
    refine (H.cofinite.union ((H.finite_zero_set_of_homomorphisms h hh ⟨z₀, sym_implies.subset hz₀⟩).image x)).subset fun w hw => ?_
    by_cases hw' : w ∈ x '' U.Ω
    · obtain ⟨z, hz, rfl⟩ := hw'
      exact Or.inr ⟨z, ⟨hz, by_contra fun h0 => hw ⟨z, sym_implies.superset ⟨hz, h0⟩, rfl⟩⟩, rfl⟩
    · exact Or.inl hw'
  have hg : ContinuousOn (fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2) V.Ω := (ENNReal.continuous_pow 2).comp_continuousOn
    ((hc a).div (D.continuous.comp_continuousOn (hc ψ)) fun z hz => (hp z hz).1).enorm
  rw [weight_function_via_norm_ratio (fun z hz => (hp z hz).2.2 0) (H.injOn.mono hVU) hfin]
  refine (((L.change 1 Y U V J hU hV).2.2.2 Y id 1 cover_has_partition_of_unity).2.2.2.1 _ hg).trans ?_
  refine submodule_generation_predicate.integral_cong_ae_eq_on (U := U) (submodule_generation_predicate.volume_of_set_difference_is_zero L.lintegral_tsum_ite_eq_change_of_vars hU hV) fun z hz => ?_
  have hzV : z ∈ V.Ω := by_contra fun h => hz.2 ⟨hz.1, h⟩
  obtain ⟨O, hO, h_xj_in_o, h_separation⟩ := hσ z hz.1
  have left_kernel_of_one_minus_eps := hV.2.2.2.2.2.2 O (σ z) hO _ h_xj_in_o (h_separation.symm ▸ hzV)
  have homogeneous_form_eval_diophantine_approximation_main_2 : V.p ∘ σ z =ᶠ[𝓝 (U.p z)] fun ξ _ => x (σ z ξ) ψ := by
    have := submodule_generation_predicate.analytic_on_tendsto hO h_xj_in_o
    rw [h_separation] at this
    filter_upwards [this (submodule_generation_predicate.refinement_open_in_parent L.lintegral_tsum_ite_eq_change_of_vars hU.1 hV hzV)] with ξ hξ
    exact funext (hp _ hξ).2.2
  have hd := ((H.weakly_differentiable_of_norm_bounded ψ).1 O _ hO).differentiableAt (hO.1.mem_nhds h_xj_in_o)
  have hpz : U.p z = fun _ => U.p z 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq, h_separation] at left_kernel_of_one_minus_eps
  rw [hpz] at left_kernel_of_one_minus_eps hd
  simp only [id, ← left_kernel_of_one_minus_eps, enorm_mul, mul_pow]
  rw [fderiv_det_equals_deriv_fin1 (F := fun ξ => x (σ z ξ) ψ) hd]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.derivative_map_closure
