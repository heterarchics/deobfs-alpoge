import Proofs.theta_series_continuity
import Proofs.analytic_jacobian_determinant
import Proofs.continuous_section_covering
import Proofs.continuity_lie_algebra_maps
import Proofs.monotone_in_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.derivative_height_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.Z.OpSubgroupStructure Matrix Filter Topology Metric
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
section
variable {N : ℕ} {p : (Fin N → ℂ) → Fin N → ℂ} {v₀ : Fin N → ℂ} {ρ : ℝ}
theorem sl2_weight_integer (a : AnalyticAt ℂ p v₀) (i : Function.Injective (fderiv ℂ p v₀)) :
    ∃ T : (Fin N → ℂ) ≃L[ℂ] Fin N → ℂ, HasStrictFDerivAt p (T : (Fin N → ℂ) →L[ℂ] Fin N → ℂ) v₀ :=
  ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℂ p v₀).toLinearMap i).toContinuousLinearEquiv,
    a.hasStrictFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩
theorem lift {O K : Set (Fin N → ℂ)} (o : IsOpen O) (analytic : ∀ v ∈ O, AnalyticAt ℂ p v ∧ Function.Injective (fderiv ℂ p v))
    (k : IsCompact K) (valuation_bound_9 : K ⊆ O) (h : ∀ v ∈ O, p v ∈ ball (p v₀) ρ →
      ∃ g, ContinuousOn g O ∧ (∀ v ∈ O, g v ∈ O ∧ p (g v) = p v) ∧ ∃ x ∈ K, v = g x) (m : v₀ ∈ O) (r : 0 < ρ) :
    ∃ σ, DifferentiableOn ℂ σ (ball (p v₀) ρ) ∧ σ (p v₀) = v₀ ∧ ∀ w ∈ ball (p v₀) ρ, σ w ∈ O ∧ p (σ w) = w := by
  classical
  have c := smoothness_elimination_density.existence_of_bounded_solution_instance O _ (p ∘ Subtype.val) (ball (p v₀) ρ) {f | Continuous f ∧ ∀ x, p (f x) = p x}
    (ContinuousOn.restrict fun v a => (analytic v a).1.continuousAt.continuousWithinAt) isOpen_ball
    (IsLocalHomeomorphOn.comp (t := O) (fun v a => (sl2_weight_integer (analytic v a).1 (analytic v a).2).elim fun T h =>
      ⟨h.toOpenPartialHomeomorph p, h.mem_toOpenPartialHomeomorph_source, rfl⟩)
      o.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn fun x _ => x.2) (fun _ => id)
    fun b hb => ⟨Subtype.val ⁻¹' K, Topology.IsInducing.subtypeVal.isCompact_preimage' k (by simpa using valuation_bound_9),
      mem_of_superset (isOpen_ball.mem_nhds hb) fun b' hb' x e => by
        obtain ⟨f, f1, f2, y, one_le_y_x, y2⟩ := h x x.2 (Set.mem_of_eq_of_mem e hb')
        exact ⟨fun z => ⟨f z, (f2 z z.2).1⟩, ⟨f1.restrict.subtype_mk _, fun z => (f2 z z.2).2⟩, ⟨y, valuation_bound_9 one_le_y_x⟩, one_le_y_x, Subtype.ext y2⟩⟩
  have index_three := mem_ball_self (x := p v₀) r
  have := (convex_ball (p v₀) ρ).contractibleSpace ⟨_, index_three⟩
  have := (isOpen_ball (x := p v₀) (ε := ρ)).locallyPathConnectedSpace
  obtain ⟨L, ⟨p_adic_prime_nonzero, l1⟩, -⟩ := c.existsUnique_continuousMap_lifts (⟨Subtype.val, continuous_subtype_val⟩ : C(ball (p v₀) ρ, _))
    (a₀ := ⟨_, index_three⟩) (e₀ := ⟨v₀, m⟩) rfl fun v => v.2
  obtain ⟨g, hg⟩ : ∃ g : (Fin N → ℂ) → Fin N → ℂ, ∀ v : ball (p v₀) ρ, g v = L v :=
    ⟨fun v => if h : v ∈ ball (p v₀) ρ then L ⟨v, h⟩ else 0, fun v => dif_pos v.2⟩
  have gc : ContinuousOn g (ball (p v₀) ρ) :=
    continuousOn_iff_continuous_restrict.2 ((continuous_subtype_val.comp L.continuous).congr fun v => (hg v).symm)
  have e : ∀ w ∈ ball (p v₀) ρ, g w ∈ O ∧ p (g w) = w := fun w u => by
    rw [hg ⟨w, u⟩]; exact ⟨(L _).2, congrFun l1 ⟨w, u⟩⟩
  refine ⟨g, fun w u => ?_, (hg ⟨_, index_three⟩).trans (congrArg Subtype.val p_adic_prime_nonzero), e⟩
  have n := isOpen_ball.mem_nhds u
  obtain ⟨T, t⟩ := sl2_weight_integer (analytic _ (e w u).1).1 (analytic _ (e w u).1).2
  exact (HasFDerivAt.of_local_left_inverse (gc.continuousAt n) t.hasFDerivAt
    (mem_of_superset n fun x a => (e x a).2)).differentiableAt.differentiableWithinAt
theorem det_norm_bound_by_operator_norm (L : (Fin N → ℂ) →L[ℂ] Fin N → ℂ) {x : ℝ} (h : ‖L‖ ≤ x) : ‖L.det‖ ≤ N.factorial * x ^ N := by
  have := Matrix.det_le (A := LinearMap.toMatrix' L.toLinearMap) (abv := NormedField.toAbsoluteValue ℂ) (x := x) fun i j =>
    (norm_le_pi_norm (L (Pi.single j 1)) i).trans ((L.le_opNorm _).trans (by rwa [Pi.norm_single, norm_one, mul_one]))
  rwa [LinearMap.det_toMatrix', Fintype.card_fin, nsmul_eq_mul] at this
theorem seminorm_growth_bound {σ : (Fin N → ℂ) → Fin N → ℂ} {β : ℝ} (d : DifferentiableAt ℂ p (σ v₀)) (s : DifferentiableOn ℂ σ (ball v₀ ρ)) (r : 0 < ρ)
    (e : ∀ w ∈ ball v₀ ρ, ‖σ w‖ ≤ β ∧ p (σ w) = w) : 1 ≤ ‖(fderiv ℂ p (σ v₀)).det‖ * (N.factorial * (2 * β / ρ) ^ N) := by
  have n := ball_mem_nhds v₀ r
  have k : fderiv ℂ p (σ v₀) ∘L fderiv ℂ σ v₀ = .id ℂ _ := (d.hasFDerivAt.comp v₀ (s.differentiableAt n).hasFDerivAt).unique
    ((hasFDerivAt_id v₀).congr_of_eventuallyEq (mem_of_superset n fun w u => (e w u).2))
  have q : (fderiv ℂ p (σ v₀)).det * (fderiv ℂ σ v₀).det = 1 :=
    (LinearMap.det_comp _ _).symm.trans ((congrArg ContinuousLinearMap.det k).trans LinearMap.det_id)
  refine (norm_one (α := ℂ)).ge.trans (q ▸ norm_mul_le_of_le le_rfl (det_norm_bound_by_operator_norm _ (Complex.norm_fderiv_le_div_of_mapsTo_ball s (fun w u => ?_) r)))
  rw [mem_closedBall_iff_norm, two_mul]
  exact norm_sub_le_of_le (e w u).1 (e _ (mem_ball_self r)).1
theorem inj {q : (Fin N → ℂ) → Fin N → ℂ} {s : ℝ} (d : DifferentiableAt ℂ p v₀) (d' : DifferentiableAt ℂ q v₀)
    (i : Function.Injective (fderiv ℂ q v₀)) (h : ∀ᶠ v in 𝓝 v₀, ‖q v - q v₀‖ ≤ s * ‖p v - p v₀‖) : Function.Injective (fderiv ℂ p v₀) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ e => (injective_iff_map_eq_zero _).1 i ξ (norm_le_zero_iff.1 ?_)
  have t : Tendsto (fun t : ℂ => v₀ + t • ξ) (𝓝[≠] 0) (𝓝 v₀) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto (d'.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero.norm
    ((d.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero.norm.const_mul s) ((t.eventually h).mono fun x a => by
      simp only [norm_smul]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left a (norm_nonneg _))
  rwa [e, norm_zero, mul_zero] at this
end
theorem norm_composition_leq {σ κ : Type} [Fintype σ] [Fintype κ] (u v : κ → ℂ) (I : σ → κ) : ‖u ∘ I - v ∘ I‖ ≤ ‖u - v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => norm_le_pi_norm (u - v) (I a)
def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition {κ : Type} (V : (κ → ℂ) → Prop) (T : Finset κ) (N : ℕ) (p : ℝ × ℝ) : Prop :=
  ∀ u, V u → (∀ i, ‖u i‖ ≤ 1) → (∀ i ∈ T, ∀ η : ℝ, ‖u i‖ ≤ η → 1 ≤ p.1 * η) → ∃ I : Fin N → κ, ∀ v v' (δ ε : ℝ), V v → V v' →
    p.2 * δ ≤ 1 → (∀ i, ‖v i - u i‖ ≤ δ) → (∀ i, ‖v' i - u i‖ ≤ δ) → 0 ≤ ε → (∀ a, ‖v (I a) - v' (I a)‖ ≤ ε) → ∀ i, ‖v i - v' i‖ ≤ p.2 * ε
set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem uniform_approx_property_instance (alternating_form : K.bounded_equivalence_instance_two) {R r N : ℕ} (b : growth_param_conditions R) (l : r ≤ R) {S : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : complex_invariance R S) (i₀ : Fin r) (T : Finset (Fin r)) :
    derivation_eval_structure (A 40 R) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (fun u => u i₀ = 1 ∧ S (u, u)) T N) := by
  have := alternating_form.sc_from_ack_two b
  have : K.sc_reaches_class (K.sc_from_ack_two b) r 0 := ⟨l⟩
  have h1 := (K.class_bounded_equivalence.of_exists_and_bound (s := K.sc_from_ack_two b) h).construct_H_from_e.comp
  have h2 : derivation_eval_structure ((K.sc_from_ack_two b).tower_10_pow_100 9) fun u : Fin r → ℂ => u i₀ = 1 ∧ S (u, u) := K.predicate_approximation_truncation (K.sc_from_ack_two b) 9
  generalize (fun u : Fin r → ℂ => u i₀ = 1 ∧ S (u, u)) = V at h2 ⊢
  replace h1 := (K.class_bounded_equivalence.of_exists_and_bound (s := K.sc_from_ack_two b) h2).comp
  unfold approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition
  exact K.bounded_equivalence_monotone (K.sc_from_ack_two b) 40

variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i₀ : κ} {y : vec_2 D.n ℝ} {T : Finset κ} {u : κ → ℂ}
variable (θ i₀) in
def injective_derivative_criterion (u : κ → ℂ) : Prop := ∃ x ∈ D.X, θ x i₀ ≠ 0 ∧ proportional_entries_from θ i₀ x = u
theorem fiber_norm_scaling (n : θ y i₀ ≠ 0) : ‖θ y - θ y i₀ • u‖ = ‖proportional_entries_from θ i₀ y - u‖ * ‖θ y i₀‖ := by
  rw [mul_comm, ← norm_smul, smul_sub]
  exact congrArg (‖· - _‖) (funext fun b => (mul_div_cancel₀ _ n).symm)
variable (c : chart_data_structure D) (h : D.Base 3 θ 𝒯) (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω)
include hA in
theorem analytic {σ : Type} [Fintype σ] (I : σ → κ) {v} (m : v ∈ c.Ω) (n : θ (c.pt v) i₀ ≠ 0) : AnalyticAt ℂ (fun v => proportional_entries_from θ i₀ (c.pt v) ∘ I) v :=
  analyticAt_pi_iff.2 fun _ => (hA _ v m).div (hA _ v m) n
include h
include c in
theorem coannihilator_map_to_series (hT : T ∈ 𝒯) (C : ℝ) : ∃ b : ℝ, ∀ y ∈ D.X, (∀ k ∈ T, ‖θ y‖ ≤ C * ‖θ y k‖) → ∃ γ ∈ D.tag_of 3, ‖multiplicative_action_instance γ y‖ ≤ b := by
  obtain ⟨𝒞, fin, block_to_move_alt, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => group_action_analytic_solution.uniform_norm_bound_on_set (θ := θ) c three_pos hT subset_rfl C x.1 x.2
  obtain ⟨b₀, bound_iterated⟩ := (fin.image b).bddAbove
  refine ⟨b₀, fun y m e => ?_⟩
  obtain ⟨γ, g, s, s1, s2⟩ := block_to_move_alt _ m
  exact ⟨γ, g, (hb s s1 _ s2 fun k w => (group_action_analytic_solution.norm_bound_invariance_under_proportionality (theta_proportional_under_action h g m)).2 (e k w)).trans (bound_iterated ⟨s, s1, rfl⟩)⟩
include hA
theorem unit_avoidance_subset (complement_mul_mu : strong_lift_property) (m : injective_derivative_criterion θ i₀ u) : ∃ (I : Fin c.N → κ) (L : ℝ), ∃ W ∈ 𝓝 u, 0 ≤ L ∧ ∀ v ∈ W, ∀ v' ∈ W, injective_derivative_criterion θ i₀ v → injective_derivative_criterion θ i₀ v' →
    ‖v - v'‖ ≤ L * ‖v ∘ I - v' ∘ I‖ := by
  obtain ⟨y, m, n, rfl⟩ := m
  obtain ⟨v, boolean_component_weight, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y m).1, (c.bij.2 y m).2.1⟩
  obtain ⟨ψ, a1, a2, a3⟩ := complement_mul_mu D 3 κ θ 𝒯 three_pos dvd_rfl h c i₀ v boolean_component_weight n
  obtain ⟨I, hI⟩ := group_action_analytic_solution.p_adic_lift_bound h hA boolean_component_weight n
  obtain ⟨E, t⟩ := sl2_weight_integer (analytic c hA I boolean_component_weight n) hI
  have g := (analytic c hA id boolean_component_weight n).hasStrictFDerivAt
  rw [← t.localInverse_apply_image] at g
  obtain ⟨L, W, w_of_EE_identity, w_of_WEx_identity⟩ := (g.comp _ t.to_localInverse).exists_lipschitzOnWith
  have t1 : Tendsto ψ (𝓝 (proportional_entries_from θ i₀ (c.pt v))) (𝓝 v) := by simpa only [a2.self_of_nhds] using a1.continuousAt.tendsto
  have t2 : Tendsto (fun u : κ → ℂ => u ∘ I) (𝓝 (proportional_entries_from θ i₀ (c.pt v))) (𝓝 _) := (continuous_pi fun a => continuous_apply (I a)).tendsto _
  refine ⟨I, L, _, (t2.eventually w_of_EE_identity).and (a3.and (t1.eventually t.eventually_left_inverse)), L.2, fun x a x' a' b b' => ?_⟩
  have k := w_of_WEx_identity.norm_sub_le a.1 a'.1
  have e := a.2.2
  have e' := a'.2.2
  rw [a.2.1 b] at e
  rw [a'.2.1 b'] at e'
  simp only [e, e', a.2.1 b, a'.2.1 b'] at k
  exact k
theorem ring_hom_aeval_eval (complement_mul_mu : strong_lift_property) (hT : T ∈ 𝒯) (τ : ℝ) : ∀ᶠ s in atTop, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (injective_derivative_criterion θ i₀) T c.N (τ, s) := by
  refine mem_iff_ultrafilter.2 fun 𝒰 le => by_contra fun n => ?_
  have k := Ultrafilter.eventually_not.2 n
  simp only [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, not_forall, injective_derivative_criterion, Set.mem_setOf_eq] at k
  obtain ⟨z, hz⟩ := (k.mono fun s ⟨_, ⟨x, a, b, e⟩, f, g, q⟩ => (⟨x, ⟨a, b⟩, e ▸ f, e ▸ g, e ▸ q⟩ :
    ∃ x, (x ∈ D.X ∧ θ x i₀ ≠ 0) ∧ (∀ i, ‖proportional_entries_from θ i₀ x i‖ ≤ 1) ∧ (∀ i ∈ T, ∀ η : ℝ, ‖proportional_entries_from θ i₀ x i‖ ≤ η → 1 ≤ τ * η) ∧ ¬ ∃ I : Fin c.N → κ,
      ∀ v v' (δ ε : ℝ), injective_derivative_criterion θ i₀ v → injective_derivative_criterion θ i₀ v' → s * δ ≤ 1 → (∀ i, ‖v i - proportional_entries_from θ i₀ x i‖ ≤ δ) → (∀ i, ‖v' i - proportional_entries_from θ i₀ x i‖ ≤ δ) → 0 ≤ ε →
        (∀ a, ‖v (I a) - v' (I a)‖ ≤ ε) → ∀ i, ‖v i - v' i‖ ≤ s * ε)).choice
  obtain ⟨u, -, t⟩ := (isCompact_closedBall (0 : κ → ℂ) 1).ultrafilter_le_nhds (𝒰.map fun s => proportional_entries_from θ i₀ (z s))
    (le_principal_iff.2 (hz.mono fun _ a => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 a.2.1)))
  replace t : Tendsto (fun s => proportional_entries_from θ i₀ (z s)) 𝒰 (𝓝 u) := t
  obtain ⟨-, y, one_le_y_x, -, -, y2⟩ := ultrafilter_limit_point_existence c h three_pos 𝒰 (hz.mono fun _ a => a.1) t hT (Finset.prod_ne_zero_iff.2 fun k a e => by
    have := ge_of_tendsto ((tendsto_pi_nhds.1 t k).norm.const_mul τ) (hz.mono fun _ q => q.2.2.1 k a _ le_rfl)
    rw [e, norm_zero, mul_zero] at this
    exact not_lt.2 this one_pos)
  obtain ⟨I, L, W, w_of_EE_identity, h_zero_smul, w_of_WEx_identity⟩ := unit_avoidance_subset c h hA complement_mul_mu ⟨y, one_le_y_x, y2⟩
  obtain ⟨r, height_zero_real, W_cubed_zero⟩ := Metric.mem_nhds_iff.1 w_of_EE_identity
  obtain ⟨s, a, s1, s2, cancellation_mod_three⟩ := (hz.and ((t.eventually (ball_mem_nhds u (half_pos height_zero_real))).and
    (le ((eventually_ge_atTop L).and (eventually_ge_atTop (2 / r)))))).exists
  refine a.2.2.2 ⟨I, fun v v' δ ε b b' d e e' ε0 f i => ?_⟩
  have w : ∀ v : κ → ℂ, (∀ i, ‖v i - proportional_entries_from θ i₀ (z s) i‖ ≤ δ) → v ∈ W := fun v e => W_cubed_zero (by
    have d0 : 0 ≤ δ := (norm_nonneg _).trans (e i)
    have d1 : dist v (proportional_entries_from θ i₀ (z s)) ≤ δ := (dist_eq_norm _ _).trans_le ((pi_norm_le_iff_of_nonneg d0).2 e)
    have d2 := (mul_le_mul_of_nonneg_right cancellation_mod_three d0).trans d
    rw [div_mul_eq_mul_div, div_le_one height_zero_real] at d2
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt d1 s1).trans_le (by linarith)))
  exact (norm_le_pi_norm (v - v') i).trans ((w_of_WEx_identity v (w v e) v' (w v' e') b b').trans
    (mul_le_mul s2 ((pi_norm_le_iff_of_nonneg ε0).2 f) (norm_nonneg _) (h_zero_smul.trans s2)))
theorem main_result (hT : T ∈ 𝒯) (m : y ∈ D.X) (n : θ y i₀ ≠ 0) {I : Fin c.N → κ} {s : ℝ} (s0 : 0 < s) (u1 : ∀ k ∈ T, s⁻¹ ≤ ‖proportional_entries_from θ i₀ y k‖)
    (minimizer_stability : ∀ v v', injective_derivative_criterion θ i₀ v → injective_derivative_criterion θ i₀ v' → ‖v - proportional_entries_from θ i₀ y‖ ≤ s⁻¹ → ‖v' - proportional_entries_from θ i₀ y‖ ≤ s⁻¹ → ‖v - v'‖ ≤ s * ‖v ∘ I - v' ∘ I‖) :
    ∃ σ, DifferentiableOn ℂ σ (ball (proportional_entries_from θ i₀ y ∘ I) (s⁻¹ * (s⁻¹ / 2))) ∧ σ (proportional_entries_from θ i₀ y ∘ I) = c.cd y ∧
      ∀ w ∈ ball (proportional_entries_from θ i₀ y ∘ I) (s⁻¹ * (s⁻¹ / 2)), σ w ∈ c.Ω ∧ proportional_entries_from θ i₀ (c.pt (σ w)) ∘ I = w := by
  have d0 := inv_pos.2 s0
  have valuation_prime_not_dvd : injective_derivative_criterion θ i₀ (proportional_entries_from θ i₀ y) := ⟨y, m, n, rfl⟩
  have exists_derivative_operator : proportional_entries_from θ i₀ (c.pt (c.cd y)) = proportional_entries_from θ i₀ y := by rw [(c.bij.2 y m).2.1]
  generalize proportional_entries_from θ i₀ y = u at *
  let O := {v ∈ c.Ω | θ (c.pt v) i₀ ≠ 0 ∧ ‖proportional_entries_from θ i₀ (c.pt v) - u‖ < s⁻¹}
  have o : IsOpen O := isOpen_iff_mem_nhds.2 fun v a => Eventually.and (c.op.1.mem_nhds a.1) (((hA i₀ v a.1).continuousAt.eventually_ne a.2.1).and
    (((analytic c hA id a.1 a.2.1).continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const a.2.2))
  have io : ∀ v ∈ O, injective_derivative_criterion θ i₀ (proportional_entries_from θ i₀ (c.pt v)) := fun v a => ⟨_, (c.bij.1 v a.1).1, a.2.1, rfl⟩
  have monomial_to_poly : ∀ x ∈ D.X, θ x i₀ ≠ 0 → ‖proportional_entries_from θ i₀ x - u‖ < s⁻¹ → c.cd x ∈ O := fun x a b e =>
    ⟨(c.bij.2 x a).1, (c.bij.2 x a).2.1.symm ▸ ⟨b, e⟩⟩
  obtain ⟨b, hb⟩ := coannihilator_map_to_series c h hT ((‖u‖ + s⁻¹ / 2) / (s⁻¹ / 2))
  have k := (isCompact_closedBall (0 : vec_2 D.n ℝ) b).inter_right (L.lie_algebra_property_instance _ _ _ D.mem).2.2.2.1
  have matrix_entry_bound_conjTranspose := (matrix_content c h).mono (Set.inter_subset_right (s := closedBall 0 b))
  obtain ⟨σ, h1, h2, h3⟩ := lift (p := fun v => proportional_entries_from θ i₀ (c.pt v) ∘ I) (v₀ := c.cd y) (ρ := s⁻¹ * (s⁻¹ / 2)) o
    (K := c.cd '' {x ∈ closedBall 0 b ∩ D.X | ‖θ x - θ x i₀ • u‖ ≤ s⁻¹ / 2 * ‖θ x i₀‖})
    (fun v a => ⟨analytic c hA I a.1 a.2.1, (group_action_analytic_solution.p_adic_lift_bound h hA a.1 a.2.1).elim fun J left_kernel_of_one_minus_eps => inj (s := s) (analytic c hA I a.1 a.2.1).differentiableAt
      (analytic c hA J a.1 a.2.1).differentiableAt left_kernel_of_one_minus_eps (mem_of_superset (o.mem_nhds a) fun x e =>
        (norm_composition_leq _ _ J).trans (minimizer_stability _ _ (io x e) (io v a) e.2.2.le a.2.2.le))⟩)
    ((k.of_isClosed_subset (k.isClosed.isClosed_le (matrix_entry_bound_conjTranspose.sub ((continuousOn_pi.1 matrix_entry_bound_conjTranspose i₀).smul continuousOn_const)).norm
      (continuousOn_const.mul (continuousOn_pi.1 matrix_entry_bound_conjTranspose i₀).norm)) (Set.sep_subset _ _)).image_of_continuousOn (c.analytic.2.mono fun _ a => a.1.2))
    (by
      rintro _ ⟨x, ⟨a, e⟩, rfl⟩
      have z : θ x i₀ ≠ 0 := fun z => h.model.ne x a.2 (by simpa [z] using e)
      rw [fiber_norm_scaling z, mul_le_mul_iff_left₀ (norm_pos_iff.2 z)] at e
      exact monomial_to_poly x a.2 z (e.trans_lt (half_lt_self d0)))
    (fun v a e => by
      have x1 := (c.bij.1 v a.1).1
      have q : ‖proportional_entries_from θ i₀ (c.pt v) - u‖ ≤ s⁻¹ / 2 := (minimizer_stability _ _ (io v a) valuation_prime_not_dvd a.2.2.le (by simpa using s0.le)).trans (by
        rw [mem_ball_iff_norm, exists_derivative_operator] at e
        exact (mul_le_mul_of_nonneg_left e.le s0.le).trans_eq (mul_inv_cancel_left₀ s0.ne' _))
      obtain ⟨γ, g, g1⟩ := hb _ x1 fun k w => (group_action_analytic_solution.norm_bound_invariance_under_proportionality (x := proportional_entries_from θ i₀ (c.pt v))
        ⟨_, a.2.1, funext fun b => (mul_div_cancel₀ _ a.2.1).symm⟩).2 (by
          have a1 := norm_le_insert' (proportional_entries_from θ i₀ (c.pt v)) u
          have a2 := norm_le_insert (proportional_entries_from θ i₀ (c.pt v) k) (u k)
          have a3 : ‖proportional_entries_from θ i₀ (c.pt v) k - u k‖ ≤ _ := norm_le_pi_norm (proportional_entries_from θ i₀ (c.pt v) - u) k
          have a_le_t_minus_invR_times_J_with_Q := u1 k w
          rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos d0)]
          exact mul_le_mul (by linarith) (by linarith) (half_pos d0).le (by positivity))
      have g2 := scaled_sum_in_lattice g x1
      have z := (nonzero_equivalence (theta_proportional_under_action h g x1) i₀).2 a.2.1
      refine ⟨fun v => c.cd (multiplicative_action_instance γ⁻¹ (c.pt v)), c.analytic.2.comp ((continuous_const.matrix_mulVec continuous_id :
        Continuous (multiplicative_action_instance γ⁻¹)).comp_continuousOn (c.analytic.1.continuousOn.mono fun _ a => a.1)) fun v a => scaled_sum_in_lattice (inv_mem g) (c.bij.1 v a.1).1,
        fun v a => ?_, _, ⟨multiplicative_action_instance γ (c.pt v), ⟨⟨mem_closedBall_zero_iff.2 g1, g2⟩, ?_⟩, rfl⟩, ?_⟩
      · have x1 := (c.bij.1 v a.1).1
        have p := theta_proportional_under_action h (inv_mem g) x1
        exact ⟨monomial_to_poly _ (scaled_sum_in_lattice (inv_mem g) x1) ((nonzero_equivalence p i₀).2 a.2.1) (theta_ratio_equality (c₀ := i₀) p ▸ a.2.2), by
          rw [(c.bij.2 _ (scaled_sum_in_lattice (inv_mem g) x1)).2.1, theta_ratio_equality p]⟩
      · rw [fiber_norm_scaling z, theta_ratio_equality (theta_proportional_under_action h g x1)]
        exact mul_le_mul_of_nonneg_right q (norm_nonneg _)
      · simp only [(c.bij.2 _ g2).2.1, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one, (c.bij.1 v a.1).2])
    ⟨(c.bij.2 y m).1, (c.bij.2 y m).2.1.symm ▸ n, by simpa [exists_derivative_operator] using s0⟩ (by positivity)
  simp only [exists_derivative_operator] at h1 h2 h3
  exact ⟨σ, h1, h2, fun w a => ⟨(h3 w a).1.1, (h3 w a).2⟩⟩
omit h in
theorem low {t v} (submonoid_element_is_nonsingular : uniformly_expressible_family D t) (boolean_component_weight : v ∈ c.Ω) (n : θ (t *ᵥ c.pt v) i₀ ≠ 0) {I : Fin c.N → κ} {w₀ : Fin c.N → ℂ} {ρ β : ℝ} (r : 0 < ρ)
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ y ∈ D.X, ‖c.cd y‖ ≤ β) (H : ∃ σ, DifferentiableOn ℂ σ (ball w₀ ρ) ∧ σ w₀ = c.cd (t *ᵥ c.pt v) ∧
      ∀ w ∈ ball w₀ ρ, σ w ∈ c.Ω ∧ proportional_entries_from θ i₀ (c.pt (σ w)) ∘ I = w) :
    1 ≤ ‖(fderiv ℂ (fun v => proportional_entries_from θ i₀ (t *ᵥ c.pt v) ∘ I) v).det‖ * (c.N.factorial * (2 * β / ρ) ^ c.N) := by
  obtain ⟨σ, h1, h2, h3⟩ := H
  have reflection_fixes_v := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation submonoid_element_is_nonsingular
  have m := c.bij.2 _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 v boolean_component_weight).1)
  have e : c.cd (t⁻¹ *ᵥ c.pt (σ w₀)) = v := by rw [h2, m.2.1, mulVec_mulVec, nonsing_inv_mul _ submonoid_element_is_nonsingular.1.1, one_mulVec, (c.bij.1 v boolean_component_weight).2]
  have d : DifferentiableAt ℂ (fun v => proportional_entries_from θ i₀ (t *ᵥ c.pt v) ∘ I) v :=
    (DifferentiableAt.comp (g := fun v => proportional_entries_from θ i₀ (c.pt v) ∘ I) v (analytic c hA I m.1 (m.2.1.symm ▸ n)).differentiableAt
      (ultraproduct_germs_and_hyperfilter.analytic_det_one_holds D c t submonoid_element_is_nonsingular v boolean_component_weight).1.differentiableAt).congr_of_eventuallyEq
      (mem_of_superset (c.op.1.mem_nhds boolean_component_weight) fun x a => congrArg (proportional_entries_from θ i₀ · ∘ I) (c.bij.2 _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 x a).1)).2.1.symm)
  rw [← e] at d ⊢
  refine seminorm_growth_bound (σ := fun w => c.cd (t⁻¹ *ᵥ c.pt (σ w))) d (fun w a =>
    (ultraproduct_germs_and_hyperfilter.analytic_det_one_holds D c _ reflection_fixes_v _ (h3 w a).1).1.differentiableAt.comp_differentiableWithinAt w (h1 w a)) r fun w a => ?_
  have k := reflection_fixes_v.2 _ (c.bij.1 _ (h3 w a).1).1
  refine ⟨extract_witness_from_existential_bounded_field_degree_framework _ k, ?_⟩
  rw [(c.bij.2 _ k).2.1, mulVec_mulVec, mul_nonsing_inv _ submonoid_element_is_nonsingular.1.1, one_mulVec]
  exact (h3 w a).2
omit c h hA
theorem eval_eq_one_and_congruence : injective_derivative_criterion θ i₀ = fun u => u i₀ = 1 ∧ pair_in_scaled_fiber_product D.X θ θ (u, u) := funext fun u => propext
  ⟨fun ⟨x, m, n, e⟩ => e ▸ ⟨div_self n, x, m, _, _, inv_ne_zero n, inv_ne_zero n,
    Prod.ext (funext fun _ => div_eq_inv_mul _ _) (funext fun _ => div_eq_inv_mul _ _)⟩, fun ⟨o, x, m, s, _, _, _, e⟩ => by
    obtain rfl : u = s • θ x := congrArg Prod.fst e
    have n := right_ne_zero_of_mul_eq_one o
    exact ⟨x, m, n, funext fun b => (div_eq_iff n).2 (by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, show s * θ x i₀ = 1 from o, one_mul])⟩⟩
theorem base_case_zero_index {α : sq_matrix D.n ℚ} (h : D.matroid_isomorphism D α) : compatible_embedding_structure D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (map_to_real_x α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.minimal_sub_object 0 ≤ ⊥) u), mulVec_zero]
theorem rational_num_bound {m b N : ℕ} {e d s : ℝ} (e0 : 0 < e) (em : e ≤ m) (s0 : 0 < s) (hs : s ≤ (m * (1 + m / e)) ^ m) (n1 : N.factorial ≤ m)
    (l : 4 * m * m ≤ b) (d0 : 0 ≤ d) (h : 1 ≤ d * (N.factorial * (2 * m / (s⁻¹ * (s⁻¹ / 2))) ^ N)) : (e / b) ^ b ≤ d := by
  have m1 : 1 ≤ m := N.factorial_pos.trans_le n1
  have shift_two := N.self_le_factorial.trans n1
  have double_poly_map : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m1
  have l' : (4 : ℝ) * m * m ≤ b := by exact_mod_cast l
  have bound_iterated : 4 * m ≤ b / e := (le_div_iff₀ e0).2 (by nlinarith)
  have k_leq_R_bound : m * (1 + m / e) ≤ b / e := by
    rw [one_add_div e0.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) e0.le
  have card_le_two_pow_T := hs.trans (pow_le_pow_left₀ (by positivity) k_leq_R_bound m)
  have block_matrix_assembly : (N.factorial : ℝ) ≤ b / e := (Nat.cast_le.2 n1).trans (by linarith)
  rw [← inv_div, inv_pow]
  generalize b / e = B at *
  have index_three : 1 ≤ B := by linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  refine h.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ index_three (show (m + m + 1) * N + 1 ≤ b by nlinarith))) d0)
  rw [show 2 * m / (s⁻¹ * (s⁻¹ / 2)) = s * s * (4 * m) by field_simp; norm_num, pow_succ', pow_mul, pow_succ, pow_add]
  gcongr
theorem tower_law_A (j R : ℕ) : A (j + 1) R = A 1 (A j R) := Function.iterate_succ_apply' _ _ _

theorem twisted_discriminant (product_height : group_action_analytic_solution.m_property) (complement_mul_mu : strong_lift_property) {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (chart_data_nonempty : domain_topology_conditions F) : transfer_data_property (iterate_99 F) S := by
  intro D R b sd l c hc x hx t i₀ submonoid_element_is_nonsingular u1 n
  have B := sd.1
  have r1 : 3 ≤ R := le_trans (by norm_num) B
  have lv : OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, r1⟩
  have h := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D c
  have hA := fun k => (jet_implies _).1 (h.jet_implies k).1
  have projective_three_points := nm.nm D 3 R sd lv
  have to_onnf_abbrev := nm.to_onnf_abbrev D D 1 0 3 3 R sd sd lv lv (fun i j => by
    rw [one_apply]; split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ tower_exp_and_integral_bounds.alpha_k_is_integer (by simp; omega) (by omega), tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (by omega)])
    (K.algebraic_element.integrable_zero_2 (s := K.sc_from_ack_two B)).al (base_case_zero_index identity_satisfies_predicate)
  rw [show (fun y => (S.C D).θ 3 (map_to_real_x (1 : sq_matrix D.n ℚ) *ᵥ y + 0)) = (S.C D).θ 3 from
    funext fun y => congrArg _ ((add_zero _).trans (one_one_id y))] at to_onnf_abbrev
  have germ_valuation_axioms : growth_param_conditions (F R) := (iterate_preserves_domain g sd 1).1
  have : K.sc_reaches_class (K.sc_from_growth g B) ((S.C D).r 3) 1 := ⟨projective_three_points.r⟩
  have : K.sc_reaches_class (K.sc_from_growth g B) c.N 0 := ⟨le_trans (by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1) sd.2.1.1⟩
  obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure⟩ : ∃ m : ℕ, 2 ^ (S.C D).r 3 ≤ m ∧ c.N.factorial ≤ m ∧ 4 * m * m ≤ b ∧ A 1 (A 40 (F R)) ≤ m ∧
      ∀ y ∈ D.X, ‖c.cd y‖ ≤ m := ⟨(K.sc_from_growth g B).tower_10_pow_100 7, K.count_in_set _ _ 7, K.count_in_set _ _ 7, (K.count_in_set (K.sc_from_growth g B) _ 9).trans (iterate_bound_by_threshold g l),
    (tower_law_A 40 _).ge.trans (A_9i_le_iterated_F g R (i := 1) (k := 7)), fun y a => (((chart_data_nonempty.at g sd 0 7).2 c hc).2.2 y a).1⟩
  have m0 : 1 ≤ m := Nat.one_le_two_pow.trans m1
  have galois_analytic_div : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  obtain ⟨v, boolean_component_weight, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x hx.1).1, (c.bij.2 x hx.1).2.1⟩
  rw [(c.bij.1 v boolean_component_weight).2]
  have one_le_y_x := submonoid_element_is_nonsingular.2 _ hx.1
  obtain ⟨T, hT, max_bound_bounded_arithmetic_instances_3_2⟩ := Finset.exists_max_image _ (fun T : Finset _ => ∏ i ∈ T, ‖(S.C D).θ 3 (t *ᵥ c.pt v) i‖ / ‖(S.C D).θ 3 (t *ᵥ c.pt v)‖)
    ((h.model.Z_F_family _ one_le_y_x).imp fun _ => And.left)
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 (projective_three_points.one T hT)
  have e1 : finset_product_norm_ratio (S.C D) (t *ᵥ c.pt v) ≤ m * ‖proportional_entries_from ((S.C D).θ 3) i₀ (t *ᵥ c.pt v) j‖ := (Finset.sum_le_card_nsmul _ _ _ max_bound_bounded_arithmetic_instances_3_2).trans (by
    rw [nsmul_eq_mul, Finset.prod_singleton]
    refine mul_le_mul (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_finset, Fintype.card_fin])))
      (le_of_le_of_eq ?_ (norm_div _ _).symm) (by positivity) m.cast_nonneg
    exact div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.2 n) (norm_le_pi_norm _ i₀))
  have e0 : 0 ≤ finset_product_norm_ratio (S.C D) (t *ᵥ c.pt v) := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  generalize finset_product_norm_ratio (S.C D) (t *ᵥ c.pt v) = e at e0 e1 ⊢
  rcases e0.eq_or_lt with rfl | e0
  · exact ⟨fun _ => i₀, by rw [zero_div, zero_pow (by nlinarith)]; exact norm_nonneg _⟩
  have t0 : 0 < m / e := by positivity
  have e2 : 1 ≤ m / e * ‖proportional_entries_from ((S.C D).θ 3) i₀ (t *ᵥ c.pt v) j‖ := by rwa [div_mul_eq_mul_div, one_le_div e0]
  have s1 : m / e ≤ (m * (1 + m / e)) ^ m := le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))
  have s0 := t0.trans_le s1
  obtain ⟨I, hI⟩ := asymptotic_relation_real_two_dim (gl_scaling_invariance.tower_one_lower_bound germ_valuation_axioms) (S := approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (injective_derivative_criterion ((S.C D).θ 3) i₀) {j} c.N) (eval_eq_one_and_congruence (θ := (S.C D).θ 3) ▸ uniform_approx_property_instance K.holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two germ_valuation_axioms projective_three_points.r to_onnf_abbrev i₀ _)
    (ring_hom_aeval_eval c h hA complement_mul_mu hT) (fun τ τ' s _ le p u a a' k => p u a a' fun i o η q =>
      (k i o η q).trans (mul_le_mul_of_nonneg_right le ((norm_nonneg _).trans q))) galois_division_valuation t0.le le_rfl _ ⟨_, one_le_y_x, n, rfl⟩ u1
    fun i o η q => e2.trans (mul_le_mul_of_nonneg_left (Finset.mem_singleton.1 o ▸ q) t0.le)
  refine ⟨I, rational_num_bound e0 (e1.trans (mul_le_of_le_one_right m.cast_nonneg (u1 j))) s0 le_rfl double_poly_map ad_J_is_idempotent_cubed (norm_nonneg _)
    (low c hA submonoid_element_is_nonsingular boolean_component_weight n (by positivity) transfer_integral_closure (main_result c h hA hT one_le_y_x n s0 (fun k o => ?_) fun w w' a a' p p' => ?_))⟩
  · rw [Finset.mem_singleton.1 o, inv_le_iff_one_le_mul₀' s0]
    exact e2.trans (mul_le_mul_of_nonneg_right s1 (norm_nonneg _))
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 (hI w w' _ _ a a' (mul_inv_cancel₀ s0.ne').le
      (fun i => (norm_le_pi_norm (w - _) i).trans p) (fun i => (norm_le_pi_norm (w' - _) i).trans p') (norm_nonneg _)
      (norm_le_pi_norm (w ∘ I - w' ∘ I)))

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.derivative_height_bounds
