import Proofs.product_manifold_charts
import Proofs.schwarz_pick_form_properties
import Proofs.homogeneous_bilinear_chart
set_option autoImplicit false

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace analytic_ratio_divisor
variable {m n N : ℕ} {p : E n → E N} {τ : E m → E n} {q : E m → E N} {y : E m}

theorem index_type_constructor (h : nondegenerate_analytic_point p (τ y)) (hq : AnalyticAt ℂ q y) (q0 : q y ≠ 0) (matrix_product_identity_with_ratios : ContinuousAt τ y)
    (e : ∀ᶠ z in 𝓝 y, ∃ t : ℂ, q z = t • p (τ z)) :
    AnalyticAt ℂ τ y ∧ ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (torsion_bound_explicit.nz h)
  have c' : ContinuousAt (fun z => p (τ z) i) y := (continuous_apply i).continuousAt.comp (h.1.continuousAt.comp matrix_product_identity_with_ratios)
  obtain ⟨r, hr⟩ : ∃ r : E m → ℂ, r = fun z => q z i / p (τ z) i := ⟨_, rfl⟩
  have rc : ContinuousAt r y := hr ▸ ((continuous_apply i).continuousAt.comp hq.continuousAt).div c' hi
  have scaled_lambda : ∀ᶠ z in 𝓝 y, r z • p (τ z) = q z := by
    filter_upwards [e, c'.eventually_ne hi] with z ⟨t, ht⟩ n0
    have : r z = t := by
      rw [hr]
      show q z i / _ = t
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ n0]
    rw [this]
    exact ht.symm
  have poly_f : r y ≠ 0 := fun z => q0 (by rw [← scaled_lambda.self_of_nhds, z, zero_smul])
  have a := torsion_bound_explicit.lift (F := fun u : ℂ × E n => u.1 • p u.2) (g := fun z => (r z, τ z))
    (analyticAt_fst.smul (h.1.comp_of_eq analyticAt_snd rfl)) ?_ (rc.prodMk matrix_product_identity_with_ratios) hq scaled_lambda
  · exact ⟨analyticAt_snd.comp a, r, analyticAt_fst.comp a, (rc.eventually_ne poly_f).and (scaled_lambda.mono fun _ => Eq.symm)⟩
  intro v ratio_le_sum_cross
  have d := (hasFDerivAt_fst (𝕜 := ℂ) (p := (r y, τ y))).smul
    (HasFDerivAt.comp (r y, τ y) (f := Prod.snd) h.1.differentiableAt.hasFDerivAt hasFDerivAt_snd)
  have := h.2 v.1 (r y • v.2) (by
    rw [map_smul, add_comm]
    exact (congrArg (· v) d.fderiv).symm.trans ratio_le_sum_cross)
  exact Prod.ext this.1 ((smul_eq_zero.1 this.2).resolve_left poly_f)

open zero_not_in_domain_I in
theorem theta_eq_zero_on_span (h : nondegenerate_analytic_point p (τ y)) (hq : AnalyticAt ℂ q y) (hτ : AnalyticAt ℂ τ y)
    (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) :
    AnalyticAt ℂ (fun z => correction_direction p (fun _ => q z) (τ z)) y := by
  have hp : AnalyticAt ℂ (fun z => p (τ z)) y := h.1.comp hτ
  let M : E m → sq_matrix n := fun z => Matrix.of fun j l => tangent_space_structure (p (τ y)) (p (τ z)) (primrec_encode_pair_iff p (τ y) l) (primrec_encode_pair_iff p (τ z) j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j =>
    analytic_division_smooth hp (nz h) (f := fun z => primrec_encode_pair_iff p (τ z) i) ((analytic_at_component h.1 i).comp hτ) _
  have d : (M y).det ≠ 0 := pullback_section h
  have a : ContDiffAt ℂ ω (fun z => (fun l => tangent_space_structure (p (τ y)) (p (τ z)) (primrec_encode_pair_iff p (τ y) l) (q z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (inverse_matrix_contdiff hM d (b := fun z l => tangent_space_structure (p (τ y)) (p (τ z)) (primrec_encode_pair_iff p (τ y) l) (q z)) fun l => analytic_division_smooth hp (nz h) hq _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, hτ.continuousAt.eventually (zero_not_in_domain_I.ev h), (det_contdiff hM).continuousAt.eventually_ne d,
    (inner_analytic_contdiff (p (τ y)) hp).continuousAt.eventually_ne (inner_self_pos (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((value_group_invariant_under_reindexing d _ u).2 (funext fun l => ?_)).trans ((value_group_invariant_under_reindexing (pullback_section i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact schwarz_form_affine_shift r _ _ c u
  · show fisher_metric_coefficient (p (τ z)) (q z) _ = _
    rw [e]
    exact schwarz_form_affine_shift (inner_self_pos (nz i)).ne' _ _ c u

end analytic_ratio_divisor

theorem implication_chain_from_local_frame_to_analytic_factorization : local_frame_properties → homogeneous_fiber_properties → analytic_factorization_spectral_sl2_analytic := fun _ _ _ _ _ _ _ _ _ h hq =>
  ⟨fun matrix_product_identity_with_ratios q0 e => analytic_ratio_divisor.index_type_constructor h hq q0 matrix_product_identity_with_ratios (((hq.continuousAt.eventually_ne q0).and e).mono fun _ a => torsion_bound_explicit.ae_proportional a.1 a.2),
    analytic_ratio_divisor.theta_eq_zero_on_span h hq⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
