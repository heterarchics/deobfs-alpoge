import Proofs.spectral_sl2_triple
import Proofs.inner_product_analyticity
set_option autoImplicit false

open Filter Topology derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
open Matrix hiding vec
open scoped InnerProductSpace

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem implication_to : gramian_properties → analytic_log_concavity → gramian_vanishing_lower_bound := by
  intro gp snd_equivariant_maps_and_constructible_functions_2 B _ _ _ n r O θ 𝓗 h p Φ t₀ x and_of_pred m hx pos
  obtain ⟨C, A, Y, C0, -, eigenvalue_condition_pullback, du, -, ho⟩ := h.frame _ m
  obtain ⟨y, weight_equiv_negation, sp, e⟩ := (gp _ p fun a => ev (x a (Φ t₀))).2.2.2.2.2 pos
  obtain ⟨K, K0, hK⟩ := and_of_pred.differentiableAt.isBigO_sub.exists_nonneg
  have squared_norm_equals_ev_norm_sq : ∀ β : Fin r → ℂ, squared_norm_vector β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  refine snd_equivariant_maps_and_constructible_functions_2 p (fun t => Matrix.of fun a b => ⟪ev (Y (Φ t) *ᵥ (y a).ofLp), ev (x b (Φ t))⟫_ℂ) _ t₀ 0 (p * (C * K ^ 3)) (fun a b => ?_) pos ?_ ?_
  · exact (main_rank_bound.analytic_det_from_analytic_coefficients and_of_pred (ho _ (hx b).1) fun i => star ((y a).ofLp i)).congr (.of_forall fun t => (main_rank_bound.zero_section_properties _ _ _).symm)
  · refine Eq.trans (congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => ‖M.det‖ ^ 2) (Matrix.ext fun a b => ?_)) e
    exact congrArg (fun u => ⟪ev u, ev (x b (Φ t₀))⟫_ℂ) ((congrArg (· *ᵥ (y a).ofLp) eigenvalue_condition_pullback).trans (one_mulVec _))
  · filter_upwards [and_of_pred.continuousAt.eventually du, hK.bound] with t d l
    have g := gp _ p fun a => ev (x a (Φ t))
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)),
      main_rank_bound.le_of_le_default g.2.1 C0 (norm_nonneg _) l (g.2.2.2.2.1 fun a => ev (Y (Φ t) *ᵥ (y a).ofLp)) fun a => ?_⟩
    have q := d.2.2 (y a).ofLp
    have u : ‖ev (y a).ofLp‖ = 1 := weight_equiv_negation.1 a
    have z : ‖ev (0 : Fin r → ℂ)‖ = 0 := norm_zero
    rw [main_rank_bound.kernel_span_preserved (fun b => (hx b).2 _) (sp.le (Submodule.subset_span ⟨a, rfl⟩)), squared_norm_equals_ev_norm_sq, squared_norm_equals_ev_norm_sq, squared_norm_equals_ev_norm_sq, squared_norm_equals_ev_norm_sq, u, z] at q
    nlinarith [sq_nonneg ‖ev ((θ (Φ t₀) (Φ t - Φ t₀))ᴴ *ᵥ (y a).ofLp)‖]
end ideal_saturation_main_theorems.spectral_sl2_analytic
