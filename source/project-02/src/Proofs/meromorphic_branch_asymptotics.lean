import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.Core

private lemma meromorphic_at_zero_monodromy_covering_lifts (β : Option ℂ) (e : ℕ) : MeromorphicAt (branch_map β e) 0 := by
  cases β with
  | none =>
    have h := ((MeromorphicAt.id (0 : ℂ)).pow e).inv
    exact h.congr (Eventually.of_forall fun s => by simp [branch_map])
  | some b =>
    have h : AnalyticAt ℂ (fun s : ℂ => b + s ^ e) 0 := analyticAt_const.add (analyticAt_id.pow e)
    exact h.meromorphicAt.congr (Eventually.of_forall fun s => by simp [branch_map])

private lemma nonconstant_near_zero (β : Option ℂ) {e : ℕ} (he : 0 < e) (c : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), branch_map β e s ≠ c := by
  have house_pow_le_pow_house : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h := (continuous_pow e).tendsto (0 : ℂ)
    rw [zero_pow he.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have kernel_nonzero : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  cases β with
  | none =>
    have h_j_bound_5 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < 1 / (‖c‖ + 1) :=
      (tendsto_norm_zero.comp house_pow_le_pow_house).eventually (gt_mem_nhds (by positivity))
    filter_upwards [kernel_nonzero, h_j_bound_5] with s hs aeval_homogeneous_scaling_span_integrality_transcendence h
    simp only [branch_map, Option.elim] at h
    have orthogonal_bracket_yields_scalar : s ^ e ≠ 0 := pow_ne_zero _ hs
    have hc : c ≠ 0 := by rintro rfl; exact inv_ne_zero orthogonal_bracket_yields_scalar h
    have h' : s ^ e = c⁻¹ := by rw [← h, inv_inv]
    rw [h', norm_inv] at aeval_homogeneous_scaling_span_integrality_transcendence
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [inv_eq_one_div, div_lt_div_iff₀ hcpos (by positivity)] at aeval_homogeneous_scaling_span_integrality_transcendence
    linarith
  | some b =>
    by_cases hcb : c = b
    · filter_upwards [kernel_nonzero] with s hs h
      simp only [branch_map, Option.elim, hcb, add_eq_left] at h
      exact pow_ne_zero _ hs h
    · have hpos : 0 < ‖c - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hcb)
      have h_j_bound_5 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < ‖c - b‖ :=
        (tendsto_norm_zero.comp house_pow_le_pow_house).eventually (gt_mem_nhds hpos)
      filter_upwards [h_j_bound_5] with s aeval_homogeneous_scaling_span_integrality_transcendence h
      simp only [branch_map, Option.elim] at h
      rw [← h, add_sub_cancel_left] at aeval_homogeneous_scaling_span_integrality_transcendence
      exact lt_irrefl _ aeval_homogeneous_scaling_span_integrality_transcendence

private lemma eventually_in_set_near_zero {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ punctured_disk e r := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow _
  have h0 : ‖(0 : ℂ)‖ ^ e < r := by rw [norm_zero, zero_pow he.ne']; exact hr
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 pfaffian_as_determinant_of_submatrix
  exact ⟨hs1, pfaffian_as_determinant_of_submatrix⟩

private lemma asymptotic_linear_combination {X : Type} (σ : ℂ → X) {κ θ : X → ℝ} {a t : ℝ} (m : ℝ) (hκ : log_growth_condition_height_bound_conjectures_3 σ κ a)
    (hθ : log_growth_condition_height_bound_conjectures_3 σ θ t) : log_growth_condition_height_bound_conjectures_3 σ (fun x => κ x - θ x / m) (a - t / m) := by
  obtain ⟨c₁, h₁⟩ := hκ
  obtain ⟨c₂, h₂⟩ := hθ
  refine ⟨c₁ + |m⁻¹| * c₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  have e : κ (σ s) - θ (σ s) / m - (a - t / m) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| := abs_sub _ _
    _ ≤ c₁ + |m⁻¹| * c₂ := by rw [abs_mul]; gcongr

private lemma rational_bound_inequality_analytic_approximation_and_vanishing (a o : ℤ) {t m : ℝ} (hm : 0 < m) (ht : t = 0 ∨ t ≤ -m)
    (h : -1 < (a : ℝ) - t / m + o) : 2 * t / m ≤ (a : ℝ) + o := by
  rcases ht with rfl | ht
  · have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a + o by omega)
    push_cast at h3
    simpa using h3
  · have hq : t / m ≤ -1 := by rw [div_le_iff₀ hm]; linarith
    have e : 2 * t / m = 2 * (t / m) := by ring
    rw [e]
    linarith

theorem core_prop_2_premise_chain_alt_holds : core_prop_2_premise_chain_alt := by
  intro l idempotent_commutes_with_a X _ C κ θ m hC hκ hθ hm add_order_eq_n top_val_eq
  obtain ⟨k, β, e, σ, r, hE⟩ := l.two_element_finset X C hC
  obtain ⟨hr, -, h_eisenstein_data, -⟩ := id hE
  obtain ⟨-, -, hInt, h_main_6, algebraic_input, -, -⟩ := l.one_dim_chart_analytic X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, weakly_diff_of_norm_bounded, -, -, h_weakly_diff_3⟩ := l.weakly_differentiable_of_norm_bounded 1 X C hC
  obtain ⟨degree_bound_2, -, -, -, h_degree_bound_48⟩ := l.degree X C hC
  have has_good_limit_6 : C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation κ := by
    obtain ⟨B, B', hB, hB', rfl⟩ := hκ
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have obtain_pair_2 := (h_weakly_diff_3 κ has_good_limit_6).1
  have h_convergence := (h_weakly_diff_3 θ hθ).1
  choose h_last_3 h_nonneg_product_18 using fun i => hInt κ i hκ
  choose a_convex_comb_tags h_20 using fun i => h_main_6 θ i hθ
  have opaque_X_property_from_group_data : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ punctured_disk (e i) r := fun i =>
    eventually_in_set_near_zero (h_eisenstein_data i).1 hr
  have h_intro_b : ∀ i, C.power_series_interpolation_condition (σ i) := by
    intro i
    have hopen : IsOpen (punctured_disk (e i) r) :=
      isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
    refine ⟨?_, fun j => ?_⟩
    · filter_upwards [opaque_X_property_from_group_data i] with s hs
      exact ⟨(h_eisenstein_data i).2.2.1.continuousAt (hopen.mem_nhds hs), ((h_eisenstein_data i).2.2.2 s hs).1⟩
    · rw [Subsingleton.elim j 0]
      refine (meromorphic_at_zero_monodromy_covering_lifts (β i) (e i)).congr ?_
      filter_upwards [opaque_X_property_from_group_data i] with s hs
      exact ((h_eisenstein_data i).2.2.2 s hs).2.symm
  have term_lghnva : ∀ i ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ i s) ≠ ξ := by
    intro i ξ
    filter_upwards [opaque_X_property_from_group_data i, nonconstant_near_zero (β i) (h_eisenstein_data i).1 (ξ 0)] with s hs kernel_nonzero h
    exact kernel_nonzero (by rw [← ((h_eisenstein_data i).2.2.2 s hs).2, h])
  have value_bound : ∀ i, a_convex_comb_tags i = 0 ∨ a_convex_comb_tags i ≤ -m := fun i => add_order_eq_n (σ i) (a_convex_comb_tags i) (h_intro_b i) (term_lghnva i) (h_20 i)
  have hφc : ContinuousOn (fun x => κ x - θ x / m) C.Ω := obtain_pair_2.sub (h_convergence.div_const m)
  have hmo := (idempotent_commutes_with_a.cond_implication X C k β e σ r (fun x => κ x - θ x / m) hC hE hφc).1
    (fun i => (h_last_3 i : ℝ) - a_convex_comb_tags i / m) (fun i => asymptotic_linear_combination (σ i) m (h_nonneg_product_18 i) (h_20 i))
  have hlt := hmo.mp top_val_eq
  have reduce_polynomial_identity_to_S : ∀ i, 2 * a_convex_comb_tags i / m ≤ (h_last_3 i : ℝ) + bounded_depth_valuation_condition.adjusted_growth_exponent (β i) (e i) := fun i =>
    rational_bound_inequality_analytic_approximation_and_vanishing _ _ hm (value_bound i) (hlt i)
  have h_decidable_eq_4 : C.frame_degree κ = -∑ i, (h_last_3 i : ℝ) := degree_bound_2 _ _ (algebraic_input κ (fun i => (h_last_3 i : ℝ)) obtain_pair_2 h_nonneg_product_18)
  have h_total_degree_6 : C.frame_degree θ = -∑ i, a_convex_comb_tags i := degree_bound_2 _ _ (algebraic_input θ a_convex_comb_tags h_convergence h_20)
  have hg := idempotent_commutes_with_a.shifted_filtration_dimension_formula_height_bound_conjectures_3 X C k β e σ r 0 1 hC hE weakly_diff_of_norm_bounded le_rfl
  have d0 : C.frame_degree 0 = 0 := by
    have := (h_degree_bound_48 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => reduce_polynomial_identity_to_S i)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold structure_with_polynomial_data.genus_2
  rw [h_decidable_eq_4, h_total_degree_6]
  push_cast
  have e2 : (2 * -∑ i, a_convex_comb_tags i) / m = -((2 * ∑ i, a_convex_comb_tags i) / m) := by ring
  rw [e2]
  linarith

end bounded_height_framework.height_bound_conjectures_2.Core
