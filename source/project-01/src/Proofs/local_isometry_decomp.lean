import Proofs.covering_structure_spectral

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem local_isometry_decomposition_implication : extended_hypotheses_spectral_sl2_analytic_2 → local_isometry_decomposition := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, hθ⟩ k U G fg_implies_finite_span s hs
  have family_restrict_to_inl := o.Box_g6_eval
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.zeta_theta_valuation_subring n N _ d a 0 J _ _ fg_implies_finite_span t ht
    obtain ⟨e, γ, -, c⟩ := fg_implies_finite_span.canonical
    obtain ⟨Γ', q, -⟩ := o.eigenvalue_condition_pullback n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ t ∈ U, projection_structure_step_filtration_projection d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  have up := fun t (ht : t ∈ U) => (o.matrix_determinant_diophantine_approximation n a _ _ _ _ _ (h t ht).2.1).2.2.2.2.1
  obtain ⟨O, over_spec_of, over_spec, Φ, μ', mt, cyclic_triplet_cost, root_of_mapped_polynomial⟩ := o.second_derivative_analysis n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) fg_implies_finite_span pj rfl
    (fun t => Γ (G t)) (fun t ht => (h t ht).2.1.matrix_determinant_polynomial_ideal_saturation_main_theorems) s hs
  choose Ψ hΨ using fun t : O => o.descent_approximation_framework n a _ _ _ _ _ (h t (over_spec t.2)).2.1 _ _ _ _ _ (Φ t) (h s hs).2.1 (root_of_mapped_polynomial t)
  have mt' := (o.chart_transition_maps n (Z (G s)) (E k) O (fun t => Z (G t)) Φ μ' mt).2 a (Γ (G s)) (Y (G s)) (π (G s)) (Ω (G s))
    (fun t => Γ (G t)) (fun t => Y (G t)) (fun t => π (G t)) (fun t => Ω (G t)) Ψ (h s hs).2.1 (fun t ht => (h t (over_spec ht)).2.1) hΨ
  obtain ⟨rk, hig⟩ := o.holomorphic_family_and_linear_extension n (Fin m → ℂ) 𝒢 (Y (G s)) (K (G s)) (E k) O (fun t => Y (G t)) (fun t => K (G t)) Ψ
    (fun t v => μ' t v ∘ π (G t)) ∅ mt'
  generalize (K (G s)).rank_in_subset = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] lp_two_complex,
      (K (G t)).P.matrix_submodule_retraction β ∧ ∀ ξ μ, homogeneous_ideal_vanishing_condition d (G t) ξ (ε (G t)) μ →
        θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (to_int_finsupp (self_matrix_representation β ((K (G t)).a_component (μ ∘ π (G t))))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (over_spec ht)).2.2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, over_spec_of, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, coefficient_true_branch d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (to_int_finsupp (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (family_restrict_to_inl.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) fg_implies_finite_span pj t (over_spec ht) v).1
    have tuple_x : global_connection_exists (μ' t v ∘ π (G t) - μ ∘ π (G t)) := (up t (over_spec ht) (μ' t v - μ)).2.1 (cyclic_triplet_cost t ht v μ hμ)
    have c := (o.linear_map_algebraic_identities n _ 𝒢 _ (K (G t)) r (β t) fr _ (μ ∘ π (G t)) ((rk t ht).2 v)
      ((up t (over_spec ht) μ).1 ((family_restrict_to_inl.1 n N d J _ _ _ _ (pj t (over_spec ht))).2.2 μ hμ).1)).2.1 tuple_x
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ideal_saturation_main_theorems.spectral_sl2_analytic
