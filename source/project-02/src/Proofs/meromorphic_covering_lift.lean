import Proofs.box_twist_implication_chain

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open _root_.bounded_height_framework.height_bound_conjectures_2.Order

private theorem group_action_property_subset {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω Ω' : Set X} (h : valid_polarization_structure G π Ω) (sym_implies : Ω' ⊆ Ω) : valid_polarization_structure G π Ω' where
  covering := h.covering.mono sym_implies
  cont := h.cont
  inv := h.inv
  surj x hx := h.surj x (sym_implies hx)
  trans z z' hz z_decomposition := h.trans z z' (sym_implies hz) z_decomposition

private theorem punctured_disc_open_and_nhds {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    IsOpen (punctured_disk e r) ∧ punctured_disk e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow e
  refine ⟨isOpen_ne.inter (isOpen_lt hc continuous_const), inter_mem_nhdsWithin _ ?_⟩
  exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [zero_pow he.ne'] using hr))

private theorem meromorphic_at_zero_monodromy_covering_lifts (β : Option ℂ) (e : ℕ) : MeromorphicAt (branch_map β e) 0 := by
  cases β with
  | none => exact ((MeromorphicAt.id 0).pow e).inv
  | some b => exact (analyticAt_const.add ((analyticAt_id).pow e)).meromorphicAt

private theorem chart_witnesses_global_property {X : Type} [TopologicalSpace X] {C C' : structure_with_polynomial_data X 1} (hp : C'.p = C.p)
    (sym_implies : C'.Ω ⊆ C.Ω) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h_log_bound_14 : C'.chart_parametrization_condition β e σ r) (i : Fin k) : C.power_series_interpolation_condition (σ i) := by
  obtain ⟨hr, -, hi, -⟩ := h_log_bound_14
  obtain ⟨he, -, hcont, hmaps⟩ := hi i
  obtain ⟨hopen, hmem⟩ := punctured_disc_open_and_nhds he hr
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [hmem] with t ht
    exact ⟨hcont.continuousAt (hopen.mem_nhds ht), sym_implies (hmaps t ht).1⟩
  · rw [Subsingleton.elim j 0]
    refine (meromorphic_at_zero_monodromy_covering_lifts (β i) (e i)).congr ?_
    filter_upwards [hmem] with t ht
    rw [← hp]
    exact ((hmaps t ht).2).symm

theorem box_twist_and_covering_conditions_imply_sum_magnitude_bound : implication_prop_5_monodromy_covering_lifts := by
  intro f_is_additive order_weight_prop_3 shrink h_sum_magnitude_bound X Z G T _ _ _ _ _ _ C π c s ψ L hC assoc_prime_loc linear_indep_scaling hc hψ hL hs hypothesis_5 h_intro_b
  have hB : {t | ¬nonvanishing_on_chart C π s (scaled_y0 t)}.Finite := order_weight_prop_3 X Z G C π s L hC assoc_prime_loc hL hs hypothesis_5
  obtain ⟨Δ', homogeneous_submodule_as_span, -, h_cong_lift⟩ := shrink X C _ hC hB
  set C' : structure_with_polynomial_data X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬nonvanishing_on_chart C π s (scaled_y0 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  obtain ⟨hL', h_discriminant_bound⟩ := h_cong_lift L hL
  obtain ⟨hψ', h_psi_bound_3⟩ := h_cong_lift ψ hψ
  have hcont : ∀ φ, C'.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((f_is_additive.weakly_differentiable_of_norm_bounded 1 X C' homogeneous_submodule_as_span).2.2.2.2.2.2.2.2 φ hφ).1
  have h_condition_5 : one_dim_setup G C' π c s L := by
    refine ⟨homogeneous_submodule_as_span, group_action_property_subset assoc_prime_loc hsub, linear_indep_scaling, hc, ?_, hcont L hL', ?_⟩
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
  choose a ha using fun i => hE.2.2.2.1 ψ i hψ'
  have h_int_exists : ∀ i, monodromy_group_property G π (σ i) (row_op_closed_property c (-a i)) := fun i =>
    h_intro_b (σ i) (a i) (chart_witnesses_global_property (C := C) (C' := C') rfl hsub h_log_bound_14 i) (ha i)
  have h_log_asymptotic_bound : C'.log_asymptotic_bound L (C'.frame_degree L) := ((f_is_additive.degree X C' homogeneous_submodule_as_span).2.2.2.2 L hL').1
  have hbound := h_sum_magnitude_bound X Z G T C' π c s L (C'.frame_degree L) k β e σ r₀ (fun i => -a i) h_condition_5 h_log_asymptotic_bound h_log_bound_14 h_int_exists
  have h_embed : C'.frame_degree ψ = -∑ i, a i :=
    (f_is_additive.degree X C' homogeneous_submodule_as_span).1 _ _ (hE.2.2.2.2.1 ψ a (hcont _ hψ') ha)
  rw [← h_psi_bound_3, ← h_discriminant_bound, h_embed]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
