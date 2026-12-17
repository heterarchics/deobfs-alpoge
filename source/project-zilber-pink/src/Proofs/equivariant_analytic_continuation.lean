import Proofs.complex_signed_sup_lipschitz

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.local_approximation_and_group_action
open Metric Filter Topology Set

theorem small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), a * τ < b :=
  ((continuous_const_mul a).continuousAt.eventually_lt continuousAt_const (by simpa using hb)).filter_mono nhdsWithin_le_nhds

namespace multiplicative_submultiplicative
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : multiplicative_submultiplicative G X e d)

def equivariant_differentiability (f : X → ℂ) : Prop := ∀ (g : G) i, DifferentiableOn ℂ (fun a => f (g • S.ψ i a)) (ball 0 1)
structure analytic_continuation_data (Ω : Set X) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (L : ι → Set X) (period_domain_seminorm_axiom_bundle : ι → G → Prop) (f : ι → X → ℂ) : Prop where
  fr : ∀ a h, period_domain_seminorm_axiom_bundle a h → ∀ x, h • x ∈ L a ↔ x ∈ S.Λ (s a)
  cls : ∀ a, ∀ x ∈ L a, ∃ h, h • S.y = x ∧ period_domain_seminorm_axiom_bundle a h
  den : ∀ h : G, h • S.y ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ u ∈ S.N r, period_domain_seminorm_axiom_bundle a (h * u)
  fixed_point_approximation_with_spectral_bound : ∀ h : G, h • S.y ∈ Ω → ∀ a b, s a = 0 → s b = 1 → ∀ u ∈ S.N η, ∀ v ∈ S.N η, period_domain_seminorm_axiom_bundle a (h * u) → period_domain_seminorm_axiom_bundle b (h * v) →
    ∀ x ∈ L a ∩ L b, S.q (h • S.y) x ≤ η → ∃ x' ∈ L a ∩ L b, S.q x x' ≤ r ∧ f a x' = f b x'
  jet_implies : ∀ a, S.equivariant_differentiability (f a)

section
variable {S} {Ω : Set X} {η r : ℝ} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {period_domain_seminorm_axiom_bundle : ι → G → Prop} {f : ι → X → ℂ}
theorem equivariant_differentiability.map_submodule_by_linear {f : X → ℂ} (hf : S.equivariant_differentiability f) (h : G) : S.equivariant_differentiability fun x => f (h • x) := fun g i => by
  simpa only [mul_smul] using hf (h * g) i
theorem analytic_continuation_data.map_submodule_by_linear (W : S.analytic_continuation_data Ω η r s L period_domain_seminorm_axiom_bundle f) (h : G) {m : X → ℂ} (hm : S.equivariant_differentiability m) : S.analytic_continuation_data {x | h • x ∈ Ω} η r s
    (fun a => {x | h • x ∈ L a}) (fun a g => period_domain_seminorm_axiom_bundle a (h * g)) fun a x => f a (h • x) * m x where
  fr a g hg x := by rw [← W.fr a _ hg, mul_smul]; rfl
  cls a x hx := by
    obtain ⟨g, e, hg⟩ := W.cls a _ hx
    exact ⟨h⁻¹ * g, by rw [mul_smul, e, inv_smul_smul], by rwa [mul_inv_cancel_left]⟩
  den g hg i := by simpa only [mul_assoc] using W.den (h * g) (by rwa [mul_smul]) i
  fixed_point_approximation_with_spectral_bound g hg a b ha hb u hu v boolean_component_weight fa fb x hx hq := by
    obtain ⟨z, hz, h1, h2⟩ := W.fixed_point_approximation_with_spectral_bound (h * g) (by rwa [mul_smul]) a b ha hb u hu v boolean_component_weight (by rwa [mul_assoc]) (by rwa [mul_assoc])
      (h • x) hx (by rwa [mul_smul, S.adjusted_quadratic_form])
    obtain ⟨z, rfl⟩ : ∃ z', z = h • z' := ⟨h⁻¹ • z, by simp⟩
    exact ⟨z, hz, by rwa [S.adjusted_quadratic_form] at h1, by rw [h2]⟩
  jet_implies a g i := (((W.jet_implies a).map_submodule_by_linear h) g i).mul (hm g i)
theorem analytic_continuation_data.scaled_y0 (W : S.analytic_continuation_data Ω η r s L period_domain_seminorm_axiom_bundle f) {a : ι} {g : G} (h : period_domain_seminorm_axiom_bundle a g) : g • S.y ∈ L a := (W.fr a g h _).2 (S.base_point_in_charts _)
theorem analytic_continuation_data.orbit_set_def (W : S.analytic_continuation_data Ω η r s L period_domain_seminorm_axiom_bundle f) {a : ι} {x z : X} {τ σ : ℝ} (hx : x ∈ L a) (hz : z ∈ L a) (t0 : 0 < τ) (t1 : τ ≤ 1)
    (s1 : σ < 1) (hb : ∀ w ∈ L a, S.q x w ≤ τ → ‖f a w‖ ≤ 1) (h : S.c * S.q x z ≤ σ * τ) : ‖f a z - f a x‖ ≤ 2 * σ := by
  obtain ⟨g, rfl, hg⟩ := W.cls a x hx
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  rw [S.adjusted_quadratic_form] at h
  have l : σ * τ < τ := by nlinarith
  obtain ⟨b, hb', rfl⟩ := S.h_ball_cover _ z ((W.fr a g hg z).1 hz) (by linarith)
  have n := (S.h_ball_approximation _ b hb').2.2.1.trans h
  have := swap_flag ((W.jet_implies a g (s a)).mono (ball_subset_ball t1)) (M := 1) (z := b) (fun p hp => by
    obtain ⟨p1, -, -, pow_four_le_two_pow⟩ := S.h_ball_approximation _ p (ball_subset_ball t1 hp)
    exact hb _ ((W.fr a g hg _).2 p1) (by rw [S.adjusted_quadratic_form]; exact pow_four_le_two_pow.trans (mem_ball_zero_iff.1 hp).le))
    (mem_ball_zero_iff.2 (n.trans_lt l))
  rw [S.combined_map_first_component, sub_zero] at this
  refine this.trans ((mul_le_mul_of_nonneg_left n (by positivity)).trans (le_of_eq ?_))
  field_simp
end

variable [ContinuousMul G] {η : ℝ}
omit S in
theorem split {O : Set G} (h : O ∈ 𝓝 1) : ∃ V, IsOpen V ∧ 1 ∈ V ∧ ∀ v ∈ V, ∀ w ∈ V, v * w ∈ O :=
  let ⟨V, h1, h2⟩ := exists_nhds_one_split h
  ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 h1, fun v a w b => h2 v (interior_subset a) w (interior_subset b)⟩

theorem prod_pow_units (hη : 0 < η) : ∃ C ≥ 1, ∃ N ≥ 0, ∃ ρ₀ > 0, ∀ r ρ : ℝ, 0 ≤ r → S.c * r ≤ ρ → ρ ≤ ρ₀ →
    ∀ Ω (ι : Type) s L period_domain_seminorm_axiom_bundle (f : ι → X → ℂ) (ε : ℝ), S.analytic_continuation_data Ω η r s L period_domain_seminorm_axiom_bundle f → S.y ∈ Ω → 0 ≤ ε →
    (∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ C * ρ → S.q S.y z ≤ C * ρ → ‖f a z - f a x‖ ≤ ε) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ N * ε := by
  have c0 := S.c_i_nonzero
  have c1 := S.c1
  obtain ⟨T, spec_condition_a, O, hO, hT⟩ := S.exists_g_properties
  obtain ⟨V, is_power_ratio, eval_subst_valuation, hV⟩ := split (inter_mem hO (S.nb.mem_of_mem hη))
  obtain ⟨r₀, height_zero_real, hr⟩ := S.nb.mem_iff.1 (is_power_ratio.mem_nhds eval_subst_valuation)
  have op : ∀ κ : G, IsOpen {g | κ⁻¹ * g ∈ V} := fun κ => is_power_ratio.preimage (continuous_const_mul _)
  obtain ⟨δ, δ0, hδ⟩ := S.main_result (isOpen_biUnion fun κ (_ : κ • S.y = S.y) => op κ) fun g hg =>
    mem_biUnion (s := {κ : G | κ • S.y = S.y}) hg (by simpa using eval_subst_valuation)
  have large_bound_formula : IsCompact {g : G | g • S.y = S.y} := S.cp.of_isClosed_subset (by
    simpa only [S.zeta_first_n_coords] using isClosed_le S.qc (continuous_const (y := 0))) fun g (hg : _ = _) => by simp [hg, S.imag_det_def]
  obtain ⟨N, triangular_action_conditions, hN⟩ := error_bound_for_injective_evaluation large_bound_formula S.cn (one_smul G S.y) (fun κ => {g | κ⁻¹ * g ∈ V}) fun κ _ =>
    (op κ).mem_nhds (by simpa using eval_subst_valuation)
  have C1 : 1 ≤ S.c * (2 * T + 1) := by nlinarith [mul_pos c0 spec_condition_a]
  refine ⟨_, C1, 8 + 8 * N, by positivity, min δ (min r₀ (min 1 η / (2 * T))), by positivity,
    fun r ρ h0 h1 h2 Ω ι s L period_domain_seminorm_axiom_bundle f ε W hy e0 ho => ?_⟩
  rw [le_min_iff, le_min_iff, le_div_iff₀ (by positivity), le_min_iff] at h2
  obtain ⟨h2, h3, h4, h5⟩ := h2
  have reduction_coordinate_height_dichotomy : r ≤ ρ := by nlinarith
  have h7 : ρ ≤ S.c * (2 * T + 1) * ρ := by nlinarith
  have h_quadratic_form_invariance : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.adjusted_quadratic_form κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ O ∩ S.N η ∧ period_domain_seminorm_axiom_bundle a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨⟨a1, a2⟩, a3, a_le_t_minus_invR_times_J_with_Q⟩ ⟨⟨bound_iterated, k_leq_R_bound⟩, card_le_two_pow_T, block_matrix_assembly⟩ property_B_monotone_in_R block_extract_lower_right => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ bound_iterated
    simp only [mul_smul, smul_left_cancel_iff, h_quadratic_form_invariance κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' : S.q S.y (g • x) ≤ ρ * (2 * T) := by nlinarith
    obtain ⟨w, ⟨w_of_EE_identity, w_of_WEx_identity⟩, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := W.fixed_point_approximation_with_spectral_bound κ (hκ.symm ▸ hy) a b property_B_monotone_in_R block_extract_lower_right _ a2 _ k_leq_R_bound (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (property_B_monotone_in_R ▸ hx), e ▸ (W.fr b g' card_le_two_pow_T z).2 (block_extract_lower_right ▸ hz)⟩
      (by rw [hκ]; linarith)
    have h_val_eq_max : S.q S.y w ≤ S.c * (2 * T + 1) * ρ := (S.finite_tiling_existence _ (g • x) _ (by linarith)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w w_of_EE_identity _ (W.scaled_y0 a3) h_val_eq_max (a_le_t_minus_invR_times_J_with_Q.trans h7)
    have double_submodule_via_product := ho b _ (W.scaled_y0 card_le_two_pow_T) w w_of_WEx_identity (block_matrix_assembly.trans h7) h_val_eq_max
    rw [← W_Ex_zero_if_EE_eigen] at double_submodule_via_product
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ V → P κ a g := fun p hp i => by
    obtain ⟨a, property_B_monotone_in_R, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, property_B_monotone_in_R, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (hr (S.nm (reduction_coordinate_height_dichotomy.trans h3) hu)), fa, by
      rw [mul_smul, h_quadratic_form_invariance p hp]; exact (S.neighborhood_quasi_metric_bound h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with property_B_monotone_in_R | property_B_monotone_in_R <;> rcases two (s b) with block_extract_lower_right | block_extract_lower_right
    · obtain ⟨o, u, group_span_via_action, h⟩ := H0 κ hκ 1
      have h := h κ (by simpa using eval_subst_valuation)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h property_B_monotone_in_R group_span_via_action,
        H1 κ hκ _ _ _ _ hb h block_extract_lower_right group_span_via_action, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb property_B_monotone_in_R block_extract_lower_right]
    · linarith [H1 κ hκ _ _ _ _ hb ha block_extract_lower_right property_B_monotone_in_R, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, group_span_via_action, h⟩ := H0 κ hκ 0
      have h := h κ (by simpa using eval_subst_valuation)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha group_span_via_action property_B_monotone_in_R,
        H1 κ hκ _ _ _ _ h hb group_span_via_action block_extract_lower_right, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  haveI : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have ideal_generation_bounds : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨κ, hκ, h⟩ := mem_iUnion₂.1 (hδ g (hq.trans h2))
    have u1 := H2 κ hκ a g _ _ ⟨mul_one (κ⁻¹ * g) ▸ hV _ h _ eval_subst_valuation, hg, hq⟩ (hu κ hκ κ (by simpa using eval_subst_valuation))
    have double_submodule_via_product := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (by positivity) (fun κ hκ p hp =>
      H2 κ hκ _ _ _ _ (hu p hp.1 κ hp.2) (hu κ hκ κ (by simpa using eval_subst_valuation))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz q_bracket_bound pm_identity
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), ideal_generation_bounds a x hx q_bracket_bound, ideal_generation_bounds b z hz pm_identity,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem lipschitz_approximation_2 (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ Ω (ι : Type) s L period_domain_seminorm_axiom_bundle (f : ι → X → ℂ),
    S.analytic_continuation_data Ω η (τ ^ 2) s L period_domain_seminorm_axiom_bundle f → ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ ε := by
  have c0 := S.c_i_nonzero
  have c1 := S.c1
  obtain ⟨C, C1, N, triangular_action_conditions, ρ₀, product_triple_homomorphism, h⟩ := S.prod_pow_units hη
  obtain ⟨σ, s0, s1, s2⟩ : ∃ σ > 0, σ < 1 ∧ N * (2 * σ) ≤ ε := by
    obtain ⟨σ, ⟨a, b⟩, c⟩ := (((small 1 one_pos).and (small (N * 2) hε)).and self_mem_nhdsWithin).exists
    exact ⟨σ, c, by linarith, by linarith⟩
  obtain ⟨δ, ⟨d1, d2⟩, (d0 : 0 < δ)⟩ := (((small C one_pos).and (small (S.c * (S.c * (2 * C))) s0)).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, d0, by nlinarith, ?_⟩
  filter_upwards [small S.c d0, small δ product_triple_homomorphism, small 1 one_pos, self_mem_nhdsWithin] with τ t1 t2 sum_bounded_by_next_growth (t0 : 0 < τ) Ω ι s L period_domain_seminorm_axiom_bundle f W
    p hp hb a b x hx z hz q_bracket_bound pm_identity
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : C * (δ * τ) ≤ τ := by nlinarith
  have := h _ (δ * τ) (sq_nonneg τ) (by nlinarith) t2.le _ _ _ _ _ _ (2 * σ) (W.map_submodule_by_linear g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz q_bracket_bound pm_identity => by
      simp only [Pi.one_apply, mul_one]
      refine W.orbit_set_def hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.finite_tiling_existence _ (g • x) _ (by rw [S.adjusted_quadratic_form]; linarith)).trans ?_)) ?_
      · rw [S.adjusted_quadratic_form]; nlinarith
      · have := S.finite_tiling_existence x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        have u : S.q x z ≤ S.c * (2 * C) * (δ * τ) := by nlinarith
        rw [S.adjusted_quadratic_form]
        nlinarith [mul_le_mul_of_nonneg_left u c0.le]) a b x hx z hz (S.adjusted_quadratic_form g _ _ ▸ q_bracket_bound) (S.adjusted_quadratic_form g _ _ ▸ pm_identity)
  simpa using this.trans s2
end multiplicative_submultiplicative
end almost_complex_lattice_automorphic.local_approximation_and_group_action
