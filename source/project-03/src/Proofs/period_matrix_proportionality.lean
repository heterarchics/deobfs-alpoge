import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.module_map_composition
import Proofs.period_matrix_proportionality_2
import Proofs.slice_differentiable_analytic

namespace transcendence_period_bounds.quadratic_form_identities

open kz_exponential_property Matrix Complex Filter Topology Polynomial
open divisibility_constraints_full (complex_scalar_proportional)
variable {ν ν' ι A A' : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [AddCommGroup A] [AddCommGroup A']
  {π : (ν → ℂ) →+ A} {π' : (ν' → ℂ) →+ A'} {f : (ν → ℂ) → ι → ℂ} {P : ℂ × ℂ} {ψ α : ℂ × ℂ → A}
  {σ : RingAut ℂ}

omit [Fintype ι] in
theorem relation_symmetric_period_matrix_proportionality {x y : ι → ℂ} (h : complex_scalar_proportional x y) : complex_scalar_proportional y x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

omit [Fintype ι] in
theorem relation_transitive_period_matrix_proportionality {x y z : ι → ℂ} (h : complex_scalar_proportional x y) (k : complex_scalar_proportional y z) : complex_scalar_proportional x z := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := k
  exact ⟨c * d, mul_ne_zero c0 d0, by rw [smul_smul]⟩

omit [Fintype ι] in
theorem relation_implies_normalized_proportional {x y : ι → ℂ} (h : complex_scalar_proportional x y) (i : ι) : (x i)⁻¹ • x = (y i)⁻¹ • y := by
  obtain ⟨c, c0, rfl⟩ := h
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ c0, mul_one]

theorem local_analytic_inverse_exists_period_matrix_proportionality (h : padic_data π f) (z₀ : ν → ℂ) : ∃ (i : ι) (G : (ι → ℂ) → ν → ℂ), f z₀ i ≠ 0 ∧
    AnalyticAt ℂ G ((f z₀ i)⁻¹ • f z₀) ∧ ∀ᶠ z in 𝓝 z₀, G ((f z i)⁻¹ • f z) = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne z₀)
  replace hi : f z₀ i ≠ 0 := hi
  have ratio_sequence : AnalyticAt ℂ f z₀ :=
    ring_automorphism_lifting.K.analytic_on_nhd_of_differentiable isOpen_univ h.diff.differentiableOn z₀ trivial
  have independent_2 : AnalyticAt ℂ (fun z => f z i) z₀ := analyticAt_pi_iff.1 ratio_sequence i
  obtain ⟨ch, hch⟩ : ∃ ch : (ν → ℂ) → ι → ℂ, ch = fun z => (f z i)⁻¹ • f z := ⟨_, rfl⟩
  have ac : AnalyticAt ℂ ch z₀ := hch ▸ (independent_2.inv hi).smul ratio_sequence
  have ev : f =ᶠ[𝓝 z₀] fun z => f z i • ch z := by
    filter_upwards [independent_2.continuousAt.eventually_ne hi] with z hz
    rw [hch, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have d := (independent_2.differentiableAt.hasFDerivAt.fun_smul ac.differentiableAt.hasFDerivAt).congr_of_eventuallyEq ev
  have inj : LinearMap.ker (fderiv ℂ ch z₀ : (ν → ℂ) →ₗ[ℂ] ι → ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    replace ht : fderiv ℂ ch z₀ t = 0 := ht
    refine h.derivative_injectivity z₀ t (fderiv ℂ (fun z => f z i) z₀ t * (f z₀ i)⁻¹) ?_
    rw [d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ht, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply]
    rw [hch, smul_smul]
  obtain ⟨L₀, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  let L := LinearMap.toContinuousLinearMap L₀
  have false_paired_element_from_galois : AnalyticAt ℂ (L ∘ ch) z₀ := (L.analyticAt _).comp ac
  have lie_algebra_map_abbrev : HasFDerivAt (L ∘ ch) (ContinuousLinearEquiv.refl ℂ (ν → ℂ) : (ν → ℂ) →L[ℂ] ν → ℂ) z₀ := by
    refine (L.hasFDerivAt.comp z₀ ac.differentiableAt.hasFDerivAt).congr_fderiv ?_
    ext1 t
    exact LinearMap.congr_fun hL t
  have supported_by_K_only : ContDiffAt ℂ ⊤ (L ∘ ch) z₀ := false_paired_element_from_galois.contDiffAt
  have n0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨i, supported_by_K_only.localInverse lie_algebra_map_abbrev n0 ∘ L, hi, ?_, ?_⟩
  · have := (supported_by_K_only.to_localInverse lie_algebra_map_abbrev n0).analyticAt
    refine AnalyticAt.comp ?_ (L.analyticAt _)
    convert this using 1
    rw [hch]; rfl
  · have := (supported_by_K_only.hasStrictFDerivAt' lie_algebra_map_abbrev n0).eventually_left_inverse
    subst hch
    exact this

theorem padic_data.implies_period_matrix_proportionality (h : padic_data π f) : nonvanishing_near_zero_period_matrix_proportionality π := by
  obtain ⟨i, G, -, -, e⟩ := local_analytic_inverse_exists_period_matrix_proportionality h 0
  refine eventually_nhdsWithin_iff.2 (e.mono fun z hz z0 p => z0 ?_)
  rw [relation_implies_normalized_proportional ((h.inj z 0).2 (by rw [p, map_zero])) i, e.self_of_nhds] at hz
  exact hz.symm

end transcendence_period_bounds.quadratic_form_identities
