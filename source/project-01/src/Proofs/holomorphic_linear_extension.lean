import Proofs.manifold_chart_structure

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

namespace holomorphic_family_and_linear_extension

theorem mono {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {n r : ℕ} {O : Set B}
    {θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} {H H' : B → Set (B → Fin r → ℂ)} (h : gauge_frame_existence n r O θ H)
    (hs : ∀ s ∈ O, H' s ⊆ H s) : gauge_frame_existence n r O θ H' := by
  refine ⟨h.isOpen, h.comm, h.nil, h.subring_of_pairs, fun s hO => ?_⟩
  obtain ⟨C, A, Y, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := h.frame s hO
  exact ⟨C, A, Y, h1, h2, h3, h4, h5, fun Ω sym_implies => reduction_coordinate_height_dichotomy Ω (hs s hO sym_implies)⟩

theorem G_map_linear_combination {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V) (a : ℂ)
    (X Y Z : E n →L[ℝ] E n) (h : P_monotone_decreasing Z = a • P_monotone_decreasing X + P_monotone_decreasing Y) : G.a_component Z = a • G.a_component X + G.a_component Y := by
  unfold clifford_module_structure.a_component
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : eval_composed_with_w_is_zero j ∘L P_monotone_decreasing Z = a • (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing X) + eval_composed_with_w_is_zero j ∘L P_monotone_decreasing Y := by
    rw [h]
    exact ContinuousLinearMap.ext fun y => rfl
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem T_in {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : operator_data_spectral_sl2_analytic S) : P.T ∈ P.adjoin_algebraic_of_algebraically_independent := by
  have h : ∀ y ∈ ({P.N, P.L, P.Λ} : Set (S →L[ℂ] S)), y ∈ P.adjoin_algebraic_of_algebraically_independent := fun y hy => Algebra.subset_adjoin hy
  exact P.adjoin_algebraic_of_algebraically_independent.add_mem (h _ (by simp)) (P.adjoin_algebraic_of_algebraically_independent.smul_mem (P.adjoin_algebraic_of_algebraically_independent.sub_mem (h _ (by simp)) (h _ (by simp))) _)

theorem fderiv_satisfies {B F : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F] (f : B → F)
    (h : ∀ (a : ℂ) v w, f (a • v + w) = a • f v + f w) : ∃ l : B →ₗ[ℂ] F, ∀ v, l v = f v := by
  have h0 : f 0 = 0 := by
    have := h 1 0 0
    simpa using this
  refine ⟨⟨⟨f, fun v w => ?_⟩, fun a v => ?_⟩, fun _ => rfl⟩
  · simpa using h 1 v w
  · simpa [h0] using h a v 0

theorem co_compatible_with_differentiation {B S : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {r : ℕ} (b : Fin r → Completion S) (f : B → S) (t : B) (h : DifferentiableAt ℂ f t) :
    DifferentiableAt ℂ (fun t => co b (f t : Completion S)) t := by
  refine differentiableAt_pi.2 fun i => ?_
  exact ((innerSL ℂ (b i)).comp (Completion.toComplL : S →L[ℂ] Completion S)).differentiableAt.comp t h

theorem co_commutes_with_smul {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {r : ℕ} (b : Fin r → Completion S) (c : ℂ)
    (s : S) : co b ((c • s : S) : Completion S) = c • co b (s : Completion S) := by
  funext i
  simp [co, Completion.coe_smul, inner_smul_right]

end holomorphic_family_and_linear_extension

theorem main_implication_chain_spectral_sl2_analytic_13 : full_hypotheses → continuous_on_sigma_section → differentiability_linear_approximation → differentiable_on_top_section → matrix_representation_spectral_sl2_analytic_3 := by
  intro h v2 v3 bound_g_by_beta_J n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 hm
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
  refine ⟨fun t ht => ⟨?_, (hV ⟨t, ht⟩).2.1⟩, fun r b fr => ?_⟩
  · obtain ⟨-, b, fr⟩ := (h.ideal_witness_finite_set_property n V G (Z t)).2 (K t)
    exact (tr t ht _ b fr).1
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
  refine ⟨fun t => self_matrix_representation (b t) ∘ₗ l t, hθ, ?_⟩
  rcases O.eq_empty_or_nonempty with hO | ⟨t₀, ht₀⟩
  · have no : ∀ t, t ∉ O := fun t => by simp [hO]
    exact ⟨hm.isOpen, fun t ht => absurd ht (no t), fun t ht => absurd ht (no t), fun t ht => absurd ht (no t),
      fun t ht => absurd ht (no t)⟩
  obtain rfl : r = K₀.rank_in_subset := (tr t₀ ht₀ r (b t₀) (fr t₀ ht₀)).1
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
  refine holomorphic_family_and_linear_extension.mono (h.holomorphic_approximation B n K₀.rank_in_subset O _ _ _ _ affine_transform) ?_
  rintro s hs x ⟨Ω, sym_implies, rfl⟩
  have top := fun t (ht : t ∈ O) => h.complex_real_smoothness_bridge n V G (Z t) (K t) (Ω t) (hm.top Ω sym_implies t ht)
  have hO : ∀ᶠ t in 𝓝 s, t ∈ O := hm.isOpen.mem_nhds hs
  refine ⟨hO.mono fun t ht => ?_, hO.mono fun t ht => ?_⟩
  · have h1 := ((h.polynomial_structure_invariance (K t).S (K t).P (conditional_select t) _ (b t) (fr t ht)).2.2.1 _ (holomorphic_family_and_linear_extension.T_in (K t).P)).2
      (((K t).top (Ω t) : (K t).S) : Completion (K t).S)
    have h2 : (K t).P.T.completion (((K t).top (Ω t) : (K t).S) : Completion (K t).S) =
        (((n : ℂ) • (K t).top (Ω t) : (K t).S) : Completion (K t).S) := by
      rw [← (top t ht).2.2.2.1]
      simp
    rw [h2, holomorphic_family_and_linear_extension.co_commutes_with_smul] at h1
    exact h1.symm
  · have h_comap_bound : O ∈ 𝓝 t := hm.isOpen.mem_nhds ht
    have h1 := holomorphic_family_and_linear_extension.co_compatible_with_differentiation b₀ _ t ((bound_g_by_beta_J n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp Ω sym_implies).differentiableAt h_comap_bound)
    refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem h_comap_bound fun u hu => ?_)
    exact ((tr u hu _ (b u) (fr u hu)).2.2.2.2.1 _ (top u hu).2.1).symm

end ideal_saturation_main_theorems.spectral_sl2_analytic
