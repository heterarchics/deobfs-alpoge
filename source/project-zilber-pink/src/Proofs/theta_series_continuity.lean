import Proofs.integer_rational_matrix
import Proofs.uniform_norm_bounds
import Proofs.bounded_function_subalgebra
import Proofs.lie_algebra_ad_stability

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open Matrix Filter Topology Metric almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {M : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {γ : gl_int D.n} {y : vec_2 D.n ℝ} {κ I : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {z : I → vec_2 D.n ℝ} {c₀ : κ} {u : κ → ℂ}

theorem theta_ratio_equality {x : vec_2 D.n ℝ} (h : valid_params_probabilistic_independence_bounds (θ x) (θ y)) : proportional_entries_from θ c₀ y = proportional_entries_from θ c₀ x := funext (normalize_proportional h c₀)
theorem tendsto_composition_gamma {l : Filter I} (g : γ ∈ D.tag_of M) (t : Tendsto z l (𝓝[D.X] y)) :
    Tendsto (fun i => multiplicative_action_instance γ (z i)) l (𝓝[D.X] multiplicative_action_instance γ y) :=
  (((continuous_const.matrix_mulVec continuous_id : Continuous (multiplicative_action_instance γ)).continuousWithinAt).tendsto_nhdsWithin
    fun _ => scaled_sum_in_lattice g).comp t
theorem mem_set_iff_norm_and_coprime {N : ℕ} {β : gl_int D.n} (g : γ ∈ D.tag_of N) (b : β ∈ D.tag_of N) : γ * β⁻¹ ∈ D.tag_of M ↔ congruent_mod_n M γ.1 β.1 := by
  refine ⟨fun h => ?_, fun h => coprime_with_N_implies_in_set (mul_mem g (inv_mem b)) ?_⟩
  · have := approx_cong_mul (unit_in_set_implies_coprime h) (congruent_mod_N_refl (A := β.1))
    rwa [one_mul, ← Units.val_mul, inv_mul_cancel_right] at this
  · have := approx_cong_mul h (congruent_mod_N_refl (A := β⁻¹.1))
    rwa [β.mul_inv] at this
theorem zmod_char_group_homomorphism (M0 : 0 < M) (𝒰 : Ultrafilter I) {g : I → gl_int D.n} (h : ∀ᶠ i in (𝒰 : Filter I), g i ∈ D.tag_of 3) :
    ∃ γ ∈ D.tag_of 3, ∀ᶠ i in (𝒰 : Filter I), γ * (g i)⁻¹ ∈ D.tag_of M := by
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨t, e⟩ := (𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M))).eq_pure_of_finite
  have k : ∀ᶠ i in (𝒰 : Filter I), (g i).1.map (Int.castRingHom (ZMod M)) = t :=
    show {t} ∈ 𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M)) by rw [e]; exact Ultrafilter.mem_pure.2 rfl
  obtain ⟨j, a, b⟩ := (h.and k).exists
  exact ⟨g j, a, (h.and k).mono fun i c => (mem_set_iff_norm_and_coprime a c.1).2 (congruent_mod_N_iff_map_zmod.2 (b.trans c.2.symm))⟩
variable (c : chart_data_structure D) (h : D.Base M θ 𝒯)
include c h
theorem matrix_content : ContinuousOn θ D.X := continuousOn_pi.2 fun k =>
  (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c).1 (h.jet_implies k).1).continuousOn.comp c.analytic.2 fun y m => (c.bij.2 y m).1).congr fun y m =>
    (congrArg (θ · k) (c.bij.2 y m).2.1).symm
theorem coefficient_ratio_limit {l : Filter I} [l.NeBot] {x : I → vec_2 D.n ℝ} (m : y ∈ D.X) (t : Tendsto z l (𝓝[D.X] y))
    (n : ∀ᶠ i in l, θ (x i) c₀ ≠ 0 ∧ valid_params_probabilistic_independence_bounds (θ (x i)) (θ (z i))) (r : Tendsto (fun i => proportional_entries_from θ c₀ (x i)) l (𝓝 u)) :
    θ y c₀ ≠ 0 ∧ proportional_entries_from θ c₀ y = u := by
  have t1 := (matrix_content c h y m).tendsto.comp t
  have e : θ y = θ y c₀ • u := tendsto_nhds_unique_of_eventuallyEq t1 ((tendsto_pi_nhds.1 t1 c₀).smul r)
    (n.mono fun i a => funext fun b => (mul_div_cancel₀ _ ((nonzero_equivalence a.2 c₀).2 a.1)).symm.trans (congrArg _ (normalize_proportional a.2 c₀ b)))
  have n0 : θ y c₀ ≠ 0 := fun w => h.model.ne y m (by rw [e, w, zero_smul])
  exact ⟨n0, funext fun b => (div_eq_iff n0).2 ((congrFun e b).trans (mul_comm _ _))⟩
theorem ultrafilter_limit_point_existence (M0 : 0 < M) (𝒰 : Ultrafilter I) (n : ∀ᶠ i in (𝒰 : Filter I), z i ∈ D.X ∧ θ (z i) c₀ ≠ 0)
    (r : Tendsto (fun i => proportional_entries_from θ c₀ (z i)) 𝒰 (𝓝 u)) {T : Finset κ} (hT : T ∈ 𝒯) (u0 : ∏ k ∈ T, u k ≠ 0) :
    ∃ (g : I → gl_int D.n) (y : vec_2 D.n ℝ), y ∈ D.X ∧ (∀ᶠ i in (𝒰 : Filter I), g i ∈ D.tag_of M) ∧
      Tendsto (fun i => multiplicative_action_instance (g i) (z i)) 𝒰 (𝓝[D.X] y) ∧ θ y c₀ ≠ 0 ∧ proportional_entries_from θ c₀ y = u := by
  obtain ⟨C, hC⟩ := ((eventually_all_finset T).2 fun k a => (tendsto_id.atTop_mul_const
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 u0 k a))).eventually_gt_atTop ‖u‖).exists
  obtain ⟨𝒞, fin, block_to_move_alt, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => group_action_analytic_solution.uniform_norm_bound_on_set (θ := θ) c M0 hT subset_rfl C x.1 x.2
  obtain ⟨b₀, bound_iterated⟩ := (fin.image b).bddAbove
  have k : ∀ᶠ i in (𝒰 : Filter I), ∃ γ, γ ∈ D.tag_of M ∧ multiplicative_action_instance γ (z i) ∈ closedBall 0 b₀ ∩ D.X := by
    filter_upwards [n, (eventually_all_finset T).2 fun k a => r.norm.eventually_lt
      ((tendsto_pi_nhds.1 r k).norm.const_mul C) (hC k a)] with i a e
    obtain ⟨γ, g, s, s1, s2⟩ := block_to_move_alt _ a.1
    have p : valid_params_probabilistic_independence_bounds (proportional_entries_from θ c₀ (z i)) (θ (z i)) := ⟨_, a.2, funext fun b => (mul_div_cancel₀ _ a.2).symm⟩
    exact ⟨γ, g, mem_closedBall_zero_iff.2 ((hb s s1 _ s2 fun k w => (group_action_analytic_solution.norm_bound_invariance_under_proportionality (theta_proportional_under_action h g a.1)).2
      ((group_action_analytic_solution.norm_bound_invariance_under_proportionality p).2 (e k w).le)).trans (bound_iterated ⟨s, s1, rfl⟩)), scaled_sum_in_lattice g a.1⟩
  obtain ⟨g, hg⟩ := k.choice
  obtain ⟨y, m, t⟩ := ((isCompact_closedBall 0 b₀).inter_right (lie_algebra_property_instance _ _ _ D.mem).2.2.2.1).ultrafilter_le_nhds
    (𝒰.map fun i => multiplicative_action_instance (g i) (z i)) (le_principal_iff.2 (hg.mono fun _ a => a.2))
  have t' : Tendsto (fun i => multiplicative_action_instance (g i) (z i)) 𝒰 (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2 ⟨t, hg.mono fun _ a => a.2.2⟩
  exact ⟨g, y, m.2, hg.mono fun _ a => a.1, t', coefficient_ratio_limit c h m.2 t'
    ((n.and hg).mono fun i a => ⟨a.1.2, theta_proportional_under_action h a.2.1 a.1.1⟩) r⟩
omit c h

theorem complement_mul_mu (product_height : group_action_analytic_solution.m_property) (ci : matrix_quadratic_form_bounds.good_uniformization_hypotheses.analytic_inverse_function_theorem_symmetric_matrix_foundation_3) : strong_lift_property := by
  intro D M κ _ θ 𝒯 M0 _ h c c₀ v boolean_component_weight h0
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D c
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (jet_implies _).1 (h.jet_implies k).1
  obtain ⟨f, hf⟩ := group_action_analytic_solution.p_adic_lift_bound h hA boolean_component_weight h0
  obtain ⟨ψ, a1, a2, -⟩ := ci _ (fun y p => proportional_entries_from θ c₀ (c.pt y) (f p)) v
    (analyticAt_pi_iff.2 fun p => (hA _ v boolean_component_weight).div (hA _ v boolean_component_weight) h0) hf
  refine ⟨fun u => ψ (u ∘ f), AnalyticAt.comp (g := ψ) (f := fun u : κ → ℂ => u ∘ f) a1 (analyticAt_pi_iff.2 fun p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) (f p)).analyticAt _), a2, mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  by_cases e : ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), ∃ x, x ∈ D.X ∧ θ x c₀ ≠ 0 ∧ proportional_entries_from θ c₀ x = u
  swap
  · exact (Ultrafilter.eventually_not.2 e).mono fun u a b => absurd b a
  obtain ⟨z, hz⟩ := e.choice
  obtain ⟨m, index_three⟩ := c.bij.1 v boolean_component_weight
  obtain ⟨T, hT, t0⟩ := h.model.Z_F_family _ m
  obtain ⟨g, y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := ultrafilter_limit_point_existence c h M0 𝒰 (hz.mono fun _ a => ⟨a.1, a.2.1⟩)
    ((tendsto_id'.2 le).congr' (hz.mono fun u a => a.2.2.symm)) hT
    (Finset.prod_ne_zero_iff.2 fun k a => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 k a) h0)
  obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := (h.sep _ one_le_y_x _ m).1 (rel_from_commuting_products def_delta_weighted_term h0 fun b => (congrFun h_self_of_nhds_2 b).symm)
  have t := tendsto_composition_gamma bound_iterated h_zero_set_cover
  rw [← k_leq_R_bound] at t
  have t' := (c.analytic.2 _ m).tendsto.comp t
  rw [index_three] at t'
  change ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), _ → proportional_entries_from θ c₀ (c.pt (ψ (u ∘ f))) = u
  filter_upwards [hz, y2, t'.eventually a2] with u a b d _
  have w := scaled_sum_in_lattice b a.1
  have k := (theta_ratio_equality (theta_proportional_under_action h bound_iterated w)).trans ((theta_ratio_equality (theta_proportional_under_action h b a.1)).trans a.2.2)
  have p := (c.bij.2 _ (scaled_sum_in_lattice bound_iterated w)).2.1
  change ψ (proportional_entries_from θ c₀ (c.pt (c.cd (multiplicative_action_instance β (multiplicative_action_instance (g u) (z u))))) ∘ f) = c.cd (multiplicative_action_instance β (multiplicative_action_instance (g u) (z u))) at d
  rw [p, k] at d
  exact (congrArg (fun s => proportional_entries_from θ c₀ (c.pt s)) d).trans ((congrArg _ p).trans k)

end almost_complex_lattice_automorphic.Z.OpSubgroupStructure
