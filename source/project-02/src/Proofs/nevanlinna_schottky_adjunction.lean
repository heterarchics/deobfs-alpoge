import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace nevanlinna_schottky_growth

theorem nonpositive_if_unbounded_near_zero {X : Type} (Ω : Set X) (σ : ℂ → X) (θ : X → ℝ) (t K : ℝ)
    (sym_implies : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ Ω) (hK : ∀ x ∈ Ω, 0 ≤ θ x + K)
    (ht : log_growth_condition_height_bound_conjectures_3 σ θ t) : t ≤ 0 := by
  by_contra h
  replace h := not_le.mp h
  obtain ⟨c, hc⟩ := ht
  have nonvanishing_log_representation : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] (0 : ℂ)) atBot := by
    simp_rw [Real.log_pow]
    push_cast
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2⟩ :=
    ((nonvanishing_log_representation.eventually_lt_atBot ((-K - c - 1) / t)).and (hc.and sym_implies)).exists
  have h1 := (lt_div_iff₀ h).mp hs1
  have h2 := (abs_le.mp pfaffian_as_determinant_of_submatrix).2
  have h3 := hK _ h_unit_valuation_2
  nlinarith

theorem approx_sub_valuation_power_properties {X : Type} (σ : ℂ → X) (κ θ : X → ℝ) (a t ε : ℝ) (hκ : log_growth_condition_height_bound_conjectures_3 σ κ a)
    (hθ : log_growth_condition_height_bound_conjectures_3 σ θ t) : log_growth_condition_height_bound_conjectures_3 σ (fun x => κ x - ε * θ x) (a - ε * t) := by
  obtain ⟨c1, h1⟩ := hκ
  obtain ⟨c2, h2⟩ := hθ
  refine ⟨c1 + |ε| * c2, ?_⟩
  filter_upwards [h1, h2] with s hs1 pfaffian_as_determinant_of_submatrix
  have e : κ (σ s) - ε * θ (σ s) - (a - ε * t) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| :=
        abs_sub _ _
    _ ≤ c1 + |ε| * c2 := by rw [abs_mul]; gcongr

theorem real_coefficient_inequality (a t o : ℤ) (ε : ℝ) (ht : t ≤ 0)
    (h : -1 < (a : ℝ) - ε * t + o) : (1 + ε) * (t : ℝ) ≤ (a : ℝ) + o := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · have h1 : t ≤ 0 - 1 := Int.le_sub_one_of_lt ht'
    have h2 : (t : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith
  · subst ht'
    have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ a + o := by omega
    have h4 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    simpa using h4

end nevanlinna_schottky_growth

theorem nevanlinna_schottky_growth : adjunction_condition := by
  intro l h_tail_span e_le_c X _ C κ θ ε hC hκ hθ h_siegel_exists hε top_val_eq
  obtain ⟨k, β, e, σ, r, hE⟩ := l.two_element_finset X C hC
  obtain ⟨hr, -, h_eisenstein_data, -⟩ := id hE
  obtain ⟨-, -, hInt, -, algebraic_input, -, -⟩ := l.one_dim_chart_analytic X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, weakly_diff_of_norm_bounded, -, -, h_weakly_diff_3⟩ := l.weakly_differentiable_of_norm_bounded 1 X C hC
  obtain ⟨degree_bound_2, -, -, -, h_degree_bound_48⟩ := l.degree X C hC
  have chain_from_atTop_convergence : ∀ φ, C.is_difference_of_basis_elements φ → C.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := by
    rintro φ ⟨B, B', hB, hB', rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have obtain_pair_2 := (h_weakly_diff_3 κ (chain_from_atTop_convergence κ hκ)).1
  have h_convergence := (h_weakly_diff_3 θ (chain_from_atTop_convergence θ hθ)).1
  choose h_last_3 h_nonneg_product_18 using fun i => hInt κ i hκ
  choose a_convex_comb_tags h_20 using fun i => hInt θ i hθ
  have hφc : ContinuousOn (fun x => κ x - ε * θ x) C.Ω := obtain_pair_2.sub (continuousOn_const.mul h_convergence)
  have add_order_eq_n := (h_tail_span X C k β e σ r (fun x => κ x - ε * θ x) hC hE hφc).1
    (fun i => (h_last_3 i : ℝ) - ε * a_convex_comb_tags i)
    (fun i => nevanlinna_schottky_growth.approx_sub_valuation_power_properties _ _ _ _ _ _ (h_nonneg_product_18 i) (h_20 i))
  have hlt := add_order_eq_n.mp top_val_eq
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ C.Ω, (0 : X → ℝ) x ≤ θ x + K := h_siegel_exists
  have h_theta_le : ∀ i, a_convex_comb_tags i ≤ 0 := by
    intro i
    have opaque_X_property_from_group_data : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
      have hc : Continuous fun s : ℂ => ‖s‖ ^ e i := continuous_norm.pow _
      have h0 : ‖(0 : ℂ)‖ ^ e i < r := by
        rw [norm_zero, zero_pow (ne_of_gt (h_eisenstein_data i).1)]
        exact hr
      have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
      filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 pfaffian_as_determinant_of_submatrix
      have hs : s ∈ punctured_disk (e i) r := by
        exact ⟨hs1, pfaffian_as_determinant_of_submatrix⟩
      exact ((h_eisenstein_data i).2.2.2 s hs).1
    have := nevanlinna_schottky_growth.nonpositive_if_unbounded_near_zero C.Ω (σ i) θ (a_convex_comb_tags i) K opaque_X_property_from_group_data (fun x hx => hK x hx) (h_20 i)
    exact_mod_cast this
  have reduce_polynomial_identity_to_S : ∀ i, (1 + ε) * (a_convex_comb_tags i : ℝ) ≤ h_last_3 i + adjusted_growth_exponent (β i) (e i) := fun i =>
    nevanlinna_schottky_growth.real_coefficient_inequality _ _ _ ε (h_theta_le i) (hlt i)
  have h_decidable_eq_4 : C.frame_degree κ = -∑ i, (h_last_3 i : ℝ) :=
    degree_bound_2 _ _ (algebraic_input κ (fun i => (h_last_3 i : ℝ)) obtain_pair_2 h_nonneg_product_18)
  have h_total_degree_6 : C.frame_degree θ = -∑ i, (a_convex_comb_tags i : ℝ) :=
    degree_bound_2 _ _ (algebraic_input θ (fun i => (a_convex_comb_tags i : ℝ)) h_convergence h_20)
  have hg := e_le_c X C k β e σ r 0 1 hC hE weakly_diff_of_norm_bounded le_rfl
  have d0 : C.frame_degree 0 = 0 := by
    have := (h_degree_bound_48 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => reduce_polynomial_identity_to_S i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold structure_with_polynomial_data.genus_2
  rw [h_decidable_eq_4, h_total_degree_6]
  push_cast
  linarith

end bounded_height_framework.height_bound_conjectures_2.bounded_depth_valuation_condition
