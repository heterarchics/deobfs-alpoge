import Proofs.product_manifold_charts
import Proofs.holomorphic_linear_extension

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem local_boundedness_from_hypotheses : full_hypotheses → continuous_on_sigma_section → differentiability_linear_approximation → matrix_representation_spectral_sl2_analytic_3 → local_boundedness_condition_spectral_sl2_analytic := by
  intro h v2 v3 perm_cond_hyp n V _ _ _ G Z₀ B _ _ _ O Z Φ μ 𝓢 hm t₀ ht₀ K₁ r b₁ h_initial v₀
  classical
  obtain ⟨K₀⟩ := (h.ideal_witness_finite_set_property n V G Z₀).1
  obtain ⟨K, rfl⟩ : ∃ K : ∀ t, cone_data_transcendence_cone_existence G (Z t), K t₀ = K₁ :=
    ⟨Function.update (fun t => (h.ideal_witness_finite_set_property n V G (Z t)).1.some) t₀ K₁, Function.update_self ..⟩
  have hV := h.eval_subst_valuation n Z₀ B O Z Φ μ 𝓢 hm
  have he : ∀ t, ∃ e : (K t).S →L[ℂ] K₀.S, ∀ ht : t ∈ O, representation_compatibility K₀ (K t) (Φ ⟨t, ht⟩) e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.lie_adjoint_and_bilinear_forms n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  have coroot_commutes_with_other_e : ∀ t, ∃ e : K₀.S →L[ℂ] (K t).S, ∀ ht : t ∈ O, representation_compatibility (K t) K₀ (Φ ⟨t, ht⟩).symm e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.lie_adjoint_and_bilinear_forms n V G Z₀ K₀ (Z t) (K t) (Φ ⟨t, ht⟩).symm
        ((h.poly_q n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 (hV ⟨t, ht⟩).1).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose e he using he
  choose e' coroot_commutes_with_other_e using coroot_commutes_with_other_e
  have hp : ∀ t : O, representation_compatibility K₀ (K t) (Φ t) (e t) ∧ representation_compatibility (K t) K₀ (Φ t).symm (e' t) := fun t => ⟨he t t.2, coroot_commutes_with_other_e t t.2⟩
  have conditional_select : ∀ t, (K t).P.main_hypothesis_hodge_spectral_operators_and_structures := fun t => ((h.ideal_witness_finite_set_property n V G (Z t)).2 (K t)).1
  obtain ⟨h_witness_86, b₀, h_witness_77⟩ := (h.ideal_witness_finite_set_property n V G Z₀).2 K₀
  have iso : ∀ t ∈ O, (K t).P.isomorphism_props K₀.P (e t) (e' t) := fun t ht =>
    (h.matrix_bound_from_data n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (coroot_commutes_with_other_e t ht)).1
  have tr := fun t (ht : t ∈ O) (r : ℕ) (b : Fin r → Completion (K t).S) (fr : (K t).P.matrix_submodule_retraction b) =>
    h.p_adic_quotient_completion (K t).S (K t).P K₀.S K₀.P (e t) (e' t) r K₀.rank_in_subset b b₀ (conditional_select t) h_witness_86 (iso t ht) fr h_witness_77
  have a_component := fun t (ht : t ∈ O) v => h.K1 n V G (Z t) (K t) (μ t v) ((hV ⟨t, ht⟩).2.1 v)
  obtain rfl : r = K₀.rank_in_subset := (tr t₀ ht₀ r b₁ h_initial).1
  have hb : ∀ t, ∃ b : Fin K₀.rank_in_subset → Completion (K t).S, t ∈ O → (K t).P.matrix_submodule_retraction b := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨-, b, fr⟩ := (h.ideal_witness_finite_set_property n V G (Z t)).2 (K t)
      have e1 := (tr t ht _ b fr).1
      generalize (K t).rank_in_subset = k at b fr e1
      subst e1
      exact ⟨b, fun _ => fr⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose b' fr' using hb
  obtain ⟨b, rfl, fr⟩ : ∃ b : ∀ t, Fin K₀.rank_in_subset → Completion (K t).S, b t₀ = b₁ ∧ ∀ t ∈ O, (K t).P.matrix_submodule_retraction (b t) := by
    refine ⟨Function.update b' t₀ b₁, Function.update_self .., fun t ht => ?_⟩
    by_cases q : t = t₀
    · subst q
      rw [Function.update_self]
      exact h_initial
    · rw [Function.update_of_ne q]
      exact fr' t ht
  have hx : ∀ t, ∃ l : B →ₗ[ℂ] (K t).S →L[ℂ] (K t).S, t ∈ O → ∀ v, l v = (K t).a_component (μ t v) := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨l, hl⟩ := holomorphic_family_and_linear_extension.fderiv_satisfies (fun v => (K t).a_component (μ t v)) fun a v w => by
        refine (h.operator_lift_algebra n V G (Z t) (K t)).2.1 _ _ fun s x => ?_
        have h1 := (a_component t ht v).1 s x
        have h2 := (a_component t ht w).1 s x
        have h3 := holomorphic_family_and_linear_extension.G_map_linear_combination G a _ _ _ ((hV ⟨t, ht⟩).2.2 a v w x)
        dsimp only at h1 h2 h3 ⊢
        rw [h3, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply, h1, h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose l hl using hx
  have hθ : ∀ t ∈ O, ∀ v, (self_matrix_representation (b t) ∘ₗ l t) v = self_matrix_representation (b t) ((K t).a_component (μ t v)) := fun t ht v => by
    rw [LinearMap.comp_apply, hl t ht v]
  have fg_implies_finite_span : continuous_family_structure O (fun t => (K t).P) (fun t v => (K t).a_component (μ t v)) (fun t v => (K t).b_component (μ t v)) K₀.P e e' :=
    ⟨hm.isOpen, h_witness_86, fun t _ => conditional_select t, iso,
      fun t ht => h.least_value_vanishing n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (coroot_commutes_with_other_e t ht) (hm.cls ⟨t, ht⟩),
      v2 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp, fun t ht v => (a_component t ht v).2.2.2.1, fun t ht v => (a_component t ht v).2.2.2.2.1,
      v3 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp⟩
  have affine_transform := h.matrix_lift_to_mv_polynomial B K₀.S K₀.P O (fun t => (K t).S) (fun t => (K t).P) (fun t v => (K t).a_component (μ t v))
    (fun t v => (K t).b_component (μ t v)) e e' K₀.rank_in_subset b b₀ fg_implies_finite_span fr h_witness_77 (fun t => self_matrix_representation (b t) ∘ₗ l t) hθ fun s hs =>
      ⟨‖LinearMap.toContinuousLinearMap (l s)‖, fun v => by
        have := (LinearMap.toContinuousLinearMap (l s)).le_opNorm v
        rwa [LinearMap.coe_toContinuousLinearMap', hl s hs v] at this⟩
  have w := affine_transform.wt t₀ ht₀ v₀
  rw [hθ t₀ ht₀ v₀] at w
  exact w

end ideal_saturation_main_theorems.spectral_sl2_analytic
