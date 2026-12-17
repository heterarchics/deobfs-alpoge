import Proofs.analytic_dependence_transfer

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_analytic
open matrix_quadratic_form_bounds theta_series_lie_algebra.C Filter Topology MvPolynomial Matrix
open matrix_quadratic_form_bounds.F (theta_specialization proportional_entries_from)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (f : frobenius_lift_theta_axioms_bundle) {𝒯 : Finset (Finset (separating_model_data g M))} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {𝔩 : Lie (g + r)} {T : triplet_structure (g + r)}
include f in
theorem analytic_at_coefficient {D Φ Ξ} (h : analytic_chart_structure 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w u =>
  coefficient_analytic f.hB1 (fun i j => h.analytic i j w u) (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1 M
include f b in
theorem derivative_injectivity {D Φ Ξ} (h : analytic_chart_structure 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ c, co M (Φ w) c ≠ 0 →
    Function.Injective (fderiv ℂ (fun w => proportional_entries_from (co M) c (Φ w)) w) := fun w z c h0 => by
  have mem : ∀ w ∈ D, Φ w ∈ extended_siegel_domain g r := fun w u => (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1
  have analytic := analytic_at_coefficient (M := M) f h w z
  refine (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan w z).1 y ?_
  have L : HasDerivAt (fun t : ℂ => w + t • y) y 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add w
  have e0 : w = w + (0 : ℂ) • y := by simp
  have ev := (show Tendsto (fun t : ℂ => w + t • y) (𝓝 0) (𝓝 w) by simpa using L.continuousAt.tendsto).eventually
    (Eventually.and (h.op.1.mem_nhds z) ((analytic c).continuousAt.eventually_ne h0))
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.analytic i j w z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  have d2 := (differentiableAt_pi.2 fun i => ((analytic i).div (analytic c) h0).differentiableAt :
    DifferentiableAt ℂ (fun w => proportional_entries_from (co M) c (Φ w)) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) w y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (w + t • y)) i) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) i) 0) 0 := fun i => by
    have u : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm (Φ w)) :=
      (((f.hB1 g r).1 _ (mem w z)).2.2.1 _).differentiableAt
    have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm (Φ w) + t • Δ) Δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm (Φ w))
    exact (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, ← e0]; rfl)).congr_deriv
      (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine b.derivative_injectivity _ (mem w z) (Matrix.of Δ) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) c) 0 / co M (Φ w) c) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t u => (mem _ u.1).1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c)).congr_of_eventuallyEq (ev.mono fun t u => (div_mul_cancel₀ _ u.2).symm))]
    simp only [Function.comp, ← e0, proportional_entries_from, Pi.zero_apply]
    ring
include G l b in
theorem annihilator_is_zero (n : compatible_tau_lie 𝔩 T) (twist_map : ∀ {K}, K ⊆ extended_siegel_domain g r → IsCompact K → {Z | (∃ γ, fixes_low_vectors γ ∧ Z = multiplicative_action_instance γ.1 '' shifted_set 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite)
    {x c} (m : x ∈ extended_siegel_domain g r) (h0 : co M x c ≠ 0) : ∃ K ⊆ extended_siegel_domain g r ∩ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔩 T), IsCompact K ∧
    ∀ᶠ u in 𝓝 (proportional_entries_from (co M) c x), ∀ z ∈ shifted_set 𝔩 T, co M z c ≠ 0 → proportional_entries_from (co M) c z = u → ∃ p ∈ K, valid_params_probabilistic_independence_bounds (co M p) (co M z) := by
  obtain ⟨⟨U, hU, xU⟩, option_elim_fun⟩ := b.off x m
  choose cc hc using option_elim_fun
  have o : ∀ i, co M x i ≠ 0 → ∀ᶠ u in 𝓝 (proportional_entries_from (co M) c x), u i ≠ 0 := fun i h =>
    (continuous_apply i).continuousAt.eventually_ne (div_ne_zero h h0)
  obtain ⟨K, K1, K2, base_case_prop⟩ := local_compact_nhds (((eventually_all_finset U).2 fun i h => o _ (Finset.prod_ne_zero_iff.1 xU i h)).and
    (eventually_all.2 fun i => o _ (hc i)))
  obtain ⟨K', s1, s2, cancellation_mod_three⟩ := b.proper K base_case_prop fun y h => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 (K2 h).1⟩, fun o => ⟨_, (K2 h).2 o⟩⟩
  refine ⟨⋃ Z ∈ {Z | (∃ γ ∈ star_preserves_lie_bracket g r M, Z = multiplicative_action_instance γ.1 '' shifted_set 𝔩 T) ∧ (Z ∩ K').Nonempty}, K' ∩ closure Z, Set.iUnion₂_subset ?_,
    Set.Finite.isCompact_biUnion ((twist_map s1 s2).subset fun _ h => ⟨h.1.imp fun _ u => ⟨bounded_element_satisfies_condition l u.1, u.2⟩, h.2⟩) fun _ _ =>
      s2.inter_right isClosed_closure, Eventually.mono K1 ?_⟩
  · rintro _ ⟨⟨γ, u, rfl⟩, -⟩ y ⟨one_le_y_x, y2⟩
    obtain ⟨𝔪, e⟩ := exists_equivariant_conjugate G γ 𝔩
    have t := (approx_trace_zero G l (bounded_element_satisfies_condition l u) e).2.2 T n.1
    obtain ⟨z, integer_matrix_one, total_scale⟩ := t.2.2.1.ge ((l.orbit_topology g r _ _ (t.1 n)).2.2.1 y (s1 one_le_y_x) (t.2.2.1 ▸ y2))
    exact ⟨s1 one_le_y_x, γ, u, z, integer_matrix_one, total_scale.symm⟩
  rintro _ h z hz - rfl
  obtain ⟨γ, u, p, hp, rfl⟩ := cancellation_mod_three z hz.1 (co M z c)⁻¹ (Set.mem_of_eq_of_mem (funext fun i => (div_eq_inv_mul _ _).symm) h)
  have : p ∈ multiplicative_action_instance γ⁻¹.1 '' shifted_set 𝔩 T := ⟨_, hz, action_inv_right G l (bounded_element_satisfies_condition l u) (s1 hp)⟩
  exact ⟨p, Set.mem_biUnion ⟨⟨_, inv_mem u, rfl⟩, p, this, hp⟩ ⟨hp, subset_closure this⟩, ((b.mem γ).1 u).2 p (s1 hp)⟩
theorem box_sum_over_finite_set {A κ : Type} (θ : A → κ → ℂ) (x : κ → ℂ) {P : MvPolynomial (κ × κ) ℂ} {k} (h : P.IsHomogeneous k) :
    (fun y => eval (fun k => θ y k.1 * x k.2) P) ∈ theta_specialization θ :=
  ⟨_, _, h.aeval (fun k => X k.1 * C (x k.2)) fun k => (isHomogeneous_X ℂ k.1).mul (isHomogeneous_C _ _), fun _ => trivial,
    funext fun y => RingHom.congr_fun (g := (eval (θ y)).comp (aeval fun k : κ × κ => X k.1 * C (x k.2) : _ →ₐ[ℂ] _).toRingHom)
      (ringHom_ext (by simp) (by simp)) P⟩
include l f in
theorem block_to_move_alt (g : ℕ) : chain_threshold_structure fun M => ∀ r (𝔩 : Lie (g + r)) T, compatible_tau_lie 𝔩 T → ∃ s, ∀ z ∈ extended_siegel_domain g r,
    (∀ f ∈ theta_specialization (co M), (∀ y ∈ shifted_set 𝔩 T, f y = 0) → f z = 0) → ∃ δ : multiplicative_submultiplicative (g + r), (compatible_tau_lie 𝔩 (multiplicative_action_instance δ.1 s) ∧ product_height 𝔩 (multiplicative_action_instance δ.1 s) = product_height 𝔩 T) ∧
      ∃ γ ∈ star_preserves_lie_bracket g r M, multiplicative_action_instance γ.1 z ∈ shifted_set 𝔩 (multiplicative_action_instance δ.1 s) := chain_threshold_structure.mono (f.subgroup_lift g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  have m := (q T n.1).1.weight_meets_normalizer l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : pair_well_formed g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.sl_condition g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, q_bracket_bound, pm_identity⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, abs_le_one_cases⟩ := (pm_identity z hz s s2.1).1 fun P hP => (q_bracket_bound P hP).2.elim fun k hk =>
    h _ (box_sum_over_finite_set (co M) (co M s) hk) fun y hy => (pm_identity y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [gl_rep_one, gl_rep_one]
      exact ⟨m.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le T hy), s2, ((l.orbit_topology g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.orbit_topology g r 𝔩 _ ((((l.orbit_stabilizer_axioms_2 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.point_stabilizer_le_submodule l).trans inf_le_right))).2.1 _ abs_le_one_cases
  have e := (l.rank_exchange g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 abs_le_one_cases c2).2.1
  rw [s2.rank_formula_two_times_dim l c2, m.rank_formula_two_times_dim l c1, ← (l.rank_exchange g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (y_in 𝔩 c1.1)⟩
end theta_series_lie_algebra.lie_algebra_analytic
