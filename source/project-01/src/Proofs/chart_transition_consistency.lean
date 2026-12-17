import Proofs.manifold_chart_structure
import Proofs.contdiff_fderiv_smoothness

open Filter Topology
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem chart_transition_consistency_from_base_and_compatibility : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → chart_transition_consistency := by
  intro L cl n Z
  obtain ⟨h1, -, -, h3, -⟩ := cl n Z
  have h4 := fun (c c' : refined_local_solution_data n Z.M) (a : complex_differentiable_chart c) (b : complex_differentiable_chart c') => h3 c c' (h1 c a).1 (h1 c' b).1
  have G := L.germ_at_zero n
  have sum_is_type_fn : ∀ c c' : refined_local_solution_data n Z.M, complex_differentiable_chart c → complex_differentiable_chart c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℂ ∞ (c' ∘ c.symm) (c x) := fun c c' a b x hx => by
    have o := c.isOpen_inter_preimage_symm c'.open_source
    refine (L.e_two_arg_function _ _ (c' ∘ c.symm) _ o fun y hy => ?_).contDiffAt (o.mem_nhds ⟨c.map_source hx.1, ?_⟩)
    · have := ((h4 c c' a b (c.symm y) ⟨c.map_target hy.1, hy.2⟩).2.2.2.2.2 a b).1
      rw [c.right_inv hy.1] at this
      exact this.differentiableWithinAt
    · rw [Set.mem_preimage, c.left_inv hx.1]
      exact hx.2
  have nb : ∀ c c' : refined_local_solution_data n Z.M, ∀ x ∈ c.source ∩ c'.source, ∀ p : E n → Prop, (∀ᶠ y in 𝓝 (c x), p y) →
      ∀ᶠ y in 𝓝 (c' x), ∃ x' ∈ c.source ∩ c'.source, y = c' x' ∧ p (c x') := fun c c' x hx p h => by
    rw [← c'.map_nhds_eq hx.2, eventually_map]
    filter_upwards [(c.open_source.inter c'.open_source).mem_nhds hx, (c.continuousAt hx.1).eventually h] with x' u v using ⟨x', u, rfl, v⟩
  intro c c' x a b hx hx'
  have one : ∀ μ W, schanuel_constants μ c W x → schanuel_constants μ c' (fun y => sqrt_eight_lambda_eta c c' (c (c'.symm y)) (W (c (c'.symm y)))) x := fun μ W l => by
    refine ⟨b, hx', (nb c c' x ⟨hx, hx'⟩ _ l.2.2).mono ?_⟩
    rintro _ ⟨x', m, rfl, period_matrix_col0, period_matrix_col1⟩
    have k := h4 c c' a b x' m
    have k' := h4 c' c b a x' ⟨m.2, m.1⟩
    obtain ⟨s, T, h_lattice_le_t, formal_derivative_coeffwise⟩ := complex_smooth_fderiv_properties.swap_sum_components (sum_is_type_fn c c' a b x' m) period_matrix_col0 k'.1 (congrArg c (c'.left_inv m.2))
    refine ⟨s, Eq.trans ?_ (congrArg P_monotone_decreasing formal_derivative_coeffwise).symm⟩
    have r : pullback_endomorphism μ c' (c' x') = (sqrt_eight_lambda_eta c c' (c x') ∘L pullback_endomorphism μ c (c x')) ∘L sqrt_eight_lambda_eta c' c (c' x') := by
      rw [pullback_endomorphism, pullback_endomorphism, c.left_inv m.1, c'.left_inv m.2, k.2.2.2.1, k'.2.2.1]
      rfl
    have lambda_slope := fun X => ((G.1 _ (k.2.2.2.2.2 a b).2).2.2.2.1 X).1
    have h_lin_indep_11 := fun X => ((G.1 _ (k'.2.2.2.2.2 b a).2).2.2.2.1 X).2
    show _ = P_monotone_decreasing (((1 : ℂ) • T + sqrt_eight_lambda_eta c c' (c x') ∘L fderiv ℝ W (c x')) ∘L sqrt_eight_lambda_eta c' c (c' x'))
    rw [r, h_lin_indep_11, h_lin_indep_11, (G.2.2 1 T _).1, (G.1 T h_lattice_le_t).2.2.2.2.1, smul_zero, zero_add, lambda_slope, lambda_slope, period_matrix_col1]
  refine ⟨one, fun μ w l => ?_, fun Ω t => ?_, ?_⟩
  · have e : pullback_vector_field w c' =ᶠ[𝓝 (c' x)] fun y => sqrt_eight_lambda_eta c c' (c (c'.symm y)) (pullback_vector_field w c (c (c'.symm y))) := by
      refine (nb c c' x ⟨hx, hx'⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show pullback_vector_field w c' (c' x') = sqrt_eight_lambda_eta c c' (c (c'.symm (c' x'))) (pullback_vector_field w c (c (c'.symm (c' x'))))
      rw [c'.left_inv m.2, pullback_vector_field, pullback_vector_field, c'.left_inv m.2, c.left_inv m.1, (h4 c c' a b x' m).2.2.2.1]
      rfl
    exact ⟨b, hx', ((one μ _ l).2.2.and e.eventuallyEq_nhds).mono fun y h => ⟨h.1.1.congr_of_eventuallyEq h.2, h.1.2.trans (congrArg P_monotone_decreasing h.2.fderiv_eq.symm)⟩⟩
  · obtain ⟨c₁, a₁, m₁, c_prime_is_valid⟩ := t x
    have e : pullback_scalar_scaled Ω c =ᶠ[𝓝 (c x)] fun y => (to_matrix (sqrt_eight_lambda_eta c c₁ y)).det * pullback_scalar_scaled Ω c₁ (c₁ (c.symm y)) := by
      refine (nb c₁ c x ⟨m₁, hx⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show pullback_scalar_scaled Ω c (c x') = (to_matrix (sqrt_eight_lambda_eta c c₁ (c x'))).det * pullback_scalar_scaled Ω c₁ (c₁ (c.symm (c x')))
      rw [c.left_inv m.2, pullback_scalar_scaled, pullback_scalar_scaled, c.left_inv m.2, c₁.left_inv m.1, (h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.1,
        (G.1 _ ((h1 c₁ a₁).2 _ (c₁.map_source m.1)).1).2.2.1, Matrix.det_mul]
      ring
    refine ((nb c₁ c x ⟨m₁, hx⟩ _ c_prime_is_valid).and e.eventuallyEq_nhds).mono ?_
    rintro _ ⟨⟨x', m, rfl, d⟩, e'⟩
    have d' : DifferentiableAt ℂ (pullback_scalar_scaled Ω c₁ ∘ c₁ ∘ c.symm) (c x') :=
      DifferentiableAt.comp (c x') (by rw [Function.comp_apply, c.left_inv m.2]; exact d) ((h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.2.2.2 a a₁).1
    exact ((complex_smooth_fderiv_properties.integrated_counting_function (sum_is_type_fn c c₁ a a₁ x' ⟨m.2, m.1⟩)).mul d').congr_of_eventuallyEq e'
  · rw [pull_map, pull_map, c.left_inv hx, c'.left_inv hx', (h4 c c' a b x ⟨hx, hx'⟩).2.2.1, ((G.1 _ ((h1 c' b).2 _ (c'.map_source hx')).1).2.2.2.2.2 _).1]

end ideal_saturation_main_theorems.spectral_sl2_analytic
