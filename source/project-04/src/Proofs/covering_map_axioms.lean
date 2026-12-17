import Proofs.holomorphic_nonvanishing_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

theorem prop_implies_three_hypotheses_covering_map_analytic_foundations_2 : modular_axioms_implies_derivative_factorization := by
  intro mk_pair_from_group_elem sh distance_p1X_2L n X _ U f hU hf
  classical
  choose r hr σ hσ h_val_ge_one using fun x (hx : x ∈ U.Ω) => local_section_through_point sh hU hx
  let D : Fin n → X → ℂ := fun j x =>
    if hx : x ∈ U.Ω then fderiv ℂ (f ∘ σ x hx) (U.p x) (Pi.single j 1) else 0
  have key : ∀ O τ, U.local_section O τ → ∀ ξ ∈ O, ∀ j, fderiv ℂ (f ∘ τ) ξ (Pi.single j 1) = D j (τ ξ) := by
    intro O τ hτ ξ hξ j
    obtain ⟨hm, hp⟩ := hτ.2.2 ξ hξ
    have he : τ =ᶠ[𝓝 ξ] σ _ hm := sections_agree_eventually sh hU hτ (hσ _ hm) hξ
      (by rw [hp]; exact mem_ball_self (hr _ hm)) (by have := h_val_ge_one _ hm; rw [hp] at this; exact this.symm)
    simp only [D, dite_eq_left hm, hp]
    rw [(he.fun_comp f).fderiv_eq]
  refine ⟨D, fun j => ?_, key⟩
  obtain ⟨a, c, hc, C, hC, hL⟩ := holomorphic_family_lipschitz_bound sh distance_p1X_2L hU (F := fun _ : Unit => f) fun _ => hf
  refine bounded_implies_class (a := a) (C := C) (fun O τ hτ => ?_) fun x hx => ?_
  · have han := (((mk_pair_from_group_elem.complex_analytic_subalgebra_discriminant_fiber_algebra n O hτ.1).1 _ (hf.1 O τ hτ)).1.fderiv).differentiableOn
    exact (han.clm_apply (differentiableOn_const (Pi.single j 1))).congr fun ξ hξ => (key O τ hτ ξ hξ j).symm
  · have hρ : 0 < ratio_def U.Δ (U.p x) := (normalized_eval_pos_iff _ _).2 (hU.2.1 x hx)
    have h_tsupport_subset_2 := pow_pos hρ a
    have hs : 0 < min (r x hx) (c * ratio_def U.Δ (U.p x)) := lt_min (hr x hx) (mul_pos hc hρ)
    have hL' := hL _ _ _ (analytic_on_subset_covering_map_analytic_foundations (hσ x hx) isOpen_ball (ball_subset_ball (min_le_left _ _)))
      (min_le_right _ _) ()
    have hb : ‖fderiv ℂ (f ∘ σ x hx) (U.p x)‖ ≤ C / ratio_def U.Δ (U.p x) ^ a := by
      refine norm_fderiv_le_of_lip' ℂ (by positivity) ?_
      filter_upwards [ball_mem_nhds _ hs] with ζ hζ
      rw [div_mul_eq_mul_div, le_div_iff₀' h_tsupport_subset_2]
      exact hL' ζ hζ
    have h1 : ‖D j x‖ ≤ C / ratio_def U.Δ (U.p x) ^ a := by
      simp only [D, dite_eq_left hx]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rwa [Pi.norm_single, norm_one, mul_one]
    rwa [le_div_iff₀' h_tsupport_subset_2] at h1

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
