import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

private theorem dense_action_restriction_monodromy_covering_lifts {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} (h : valid_polarization_structure G π univ) (Ω : Set X) : valid_polarization_structure G π Ω where
  covering := h.covering.mono (subset_univ Ω)
  cont := h.cont
  inv := h.inv
  surj x _ := h.surj x (mem_univ x)
  trans z z' _ hz := h.trans z z' (mem_univ _) hz

private theorem coloring_extension {X : Type} [TopologicalSpace X] {d : ℕ} (C : structure_with_polynomial_data X 1) (y : X → lifting_data_valuation_ring_axioms (d + 2))
    (hy : C.is_admissible_tuple y) : C.admissible_data_condition_linear_recurrence_and_polynomial_bounds (eval_at_gen_hom y) := by
  refine ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨?_, rfl⟩⟩
  show 0 < ∑ i, ‖y x i‖ ^ 2
  have h1 : ‖y x 1‖ ^ 2 = 1 := by rw [(hy.2.1 x).2.2]; simp
  calc (0 : ℝ) < ‖y x 1‖ ^ 2 := by rw [h1]; exact one_pos
    _ ≤ ∑ i, ‖y x i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)

theorem order_prop_16_chain : order_prop_16 := by
  intro f_is_additive log_transform_prop order_weight_prop_3 shrink order_prop_15_2 d A X Z _ _ _ C y π ι s L hC hy pullback_pos_def_instance hL hs hypothesis_5
  have assoc_prime_loc : ∀ Ω, valid_polarization_structure A.G π Ω := dense_action_restriction_monodromy_covering_lifts pullback_pos_def_instance.1
  have hB : {t | ¬nonvanishing_on_chart C π s (scaled_y0 t)}.Finite := order_weight_prop_3 X Z A.G C π s L hC (assoc_prime_loc _) hL hs hypothesis_5
  obtain ⟨Δ', homogeneous_submodule_as_span, infimum_related_value, h_cong_lift⟩ := shrink X C _ hC hB
  set C' : structure_with_polynomial_data X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬nonvanishing_on_chart C π s (scaled_y0 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  have h_good_limit_6 : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (eval_at_gen_hom y) := Submodule.subset_span (coloring_extension C y hy)
  obtain ⟨hL', h_discriminant_bound⟩ := h_cong_lift L hL
  obtain ⟨h_exists_pair, h_pair_3⟩ := h_cong_lift _ h_good_limit_6
  have hcont : ∀ φ, C'.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((f_is_additive.weakly_differentiable_of_norm_bounded 1 X C' homogeneous_submodule_as_span).2.2.2.2.2.2.2.2 φ hφ).1
  have h_condition_5 : one_dim_setup A.G C' π A.c s L := by
    refine ⟨homogeneous_submodule_as_span, assoc_prime_loc _, A.w_bounded_cocycle, A.int_matrix_to_rat_smul, ?_, hcont L hL', ?_⟩
    · exact ⟨fun O σ hσ => hs.1 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hsub (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩,
        hs.2.imp fun K hK x hx => hK x (hsub hx)⟩
    · intro ξ x hx
      have hA : nonvanishing_on_chart C π s (scaled_y0 (C.p x 0)) := by
        by_contra h
        exact hx.1.2 h
      have existence_special_eigenvector : C.p x = scaled_y0 (C.p x 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      exact hA x ⟨hx.1.1, existence_special_eigenvector⟩
  obtain ⟨k, β, e, σ, r₀, h_log_bound_14⟩ := f_is_additive.two_element_finset X C' homogeneous_submodule_as_span
  have hE := f_is_additive.one_dim_chart_analytic X C' k β e σ r₀ homogeneous_submodule_as_span h_log_bound_14
  choose a ha using fun i => hE.2.2.2.1 (eval_at_gen_hom y) i h_exists_pair
  have h_rotation_invariant : ∀ i, cocycle_periodicity_property A.G π A.c (σ i) (-a i) := by
    intro i
    have h_meromorphic_on : ∀ j, MeromorphicAt (fun t => (y ∘ σ i) t j) 0 := fun j =>
      (hE.2.1 _ (infimum_related_value _ (hy.2.2 j)).1).mp (infimum_related_value _ (hy.2.2 j)) i
    have key := log_transform_prop d A (y ∘ σ i) (a i) h_meromorphic_on
      (Filter.Eventually.of_forall fun t => ⟨(hy.2.1 _).1, (hy.2.1 _).2.1⟩) (ha i)
    unfold cocycle_periodicity_property at key ⊢
    filter_upwards [key] with r hr γ hγ h_gamma_prop g hg
    refine hr (ι ∘ γ) (pullback_pos_def_instance.2.1.comp_continuousOn hγ) (fun θ hθ => ?_) g ?_
    · simp only [Function.comp]
      rw [pullback_pos_def_instance.2.2.2, h_gamma_prop θ hθ]
    · simp only [Function.comp]
      rw [hg, pullback_pos_def_instance.2.2.1]
  have : Nonempty A.T := ⟨A.t₀⟩
  have h_log_asymptotic_bound : C'.log_asymptotic_bound L (C'.frame_degree L) := ((f_is_additive.degree X C' homogeneous_submodule_as_span).2.2.2.2 L hL').1
  have hbound := order_prop_15_2 X Z A.G A.T C' π A.c s L (C'.frame_degree L) k β e σ r₀ (fun i => -a i) h_condition_5 h_log_asymptotic_bound
    h_log_bound_14 h_rotation_invariant
  have h_adjoin_finite_rank : C'.frame_degree (eval_at_gen_hom y) = -∑ i, a i :=
    (f_is_additive.degree X C' homogeneous_submodule_as_span).1 _ _ (hE.2.2.2.2.1 (eval_at_gen_hom y) a (hcont _ h_exists_pair) ha)
  rw [← h_pair_3, ← h_discriminant_bound, h_adjoin_finite_rank]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end bounded_height_framework.height_bound_conjectures_2.Order
