import Proofs.integral_covering_lifting_2
import Proofs.system_encoding_descent

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem full_reduction_structure_axioms.congr {g N : ℕ} {e : ℤ} {C C₁ D : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g} (h : full_reduction_structure_axioms C N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), C₁ s = C s) : full_reduction_structure_axioms C₁ N e D := by
  obtain ⟨hN, r, hr, hd, frame_derivative_formula, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → C₁ (s ^ N) = C (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun j w => (hd j w).mono hsub, fun s hs => frame_derivative_formula s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (diff_subset_diff_left hsub)).congr fun s hs => ?_, fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem pointwise_eq {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {β β' : X → ℝ} (h : U.algebraic_independence_bounding β)
    (he : ∀ x ∈ U.Ω, β x = β' x) : U.algebraic_independence_bounding β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem trivial_domain {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X 0} (hU : U.connected_branch_chart) (β : X → ℝ) : U.algebraic_independence_bounding β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩,
    fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

def grid_index_set (g : ℕ) : Finset (ℕ × ℕ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc 1 ((4 * g + 2) ^ 2)

theorem log_of_component_equals_integral {X : Type} {g : ℕ} (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g) (x : X) :
    log_weighted_sum C (grid_index_set g) (small g) x = Real.log (C x).top_val := by
  unfold log_weighted_sum step_function_structure_matrix_step_filtration_foundations.top_val height_bound_conjectures_2.max_abs_value main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
  congr 1
  rw [Finset.sum_coe_sort (grid_index_set g) fun p => ‖(C x).c p.1 p.2 ^ (small g / p.2)‖ ^ 2]
  refine Finset.sum_nbij' (fun p => (p.1, (p.2 : ℤ))) (fun p => (p.1, p.2.toNat)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, w⟩ h
    simp only [grid_index_set, full_index_range, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at h ⊢
    exact ⟨⟨h.1, by omega, by exact_mod_cast h.2.2⟩, by omega⟩
  · rintro ⟨j, w⟩ h
    simp only [grid_index_set, full_index_range, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at h ⊢
    exact ⟨h.1.1, by omega, Int.toNat_le.2 (by exact_mod_cast h.1.2.2)⟩
  · rintro ⟨j, w⟩ _
    simp
  · rintro ⟨j, w⟩ h
    simp only [Finset.mem_filter] at h
    simp [h.2.le]
  · rintro ⟨j, w⟩ _
    simp only [norm_pow, Int.toNat_natCast, ← pow_mul, mul_comm]

theorem substitution_congr_from_data (integrally_closed_curve : integrally_closed_curve_properties) {X : Type} [TopologicalSpace X] {n g : ℕ} {U : structure_with_polynomial_data X n}
    {C : X → step_function_structure_matrix_step_filtration_foundations ℂ g} {G : Finset ℕ} {ψ : X → ℝ} (h : good_covering_structure U C G ψ) :
    covering_pair_condition_integral_covering_and_lifting U C (grid_index_set g) (small g) := by
  refine ⟨Nat.factorial_pos _, fun p hp => ?_, fun x _ => ?_⟩
  · simp only [grid_index_set, Finset.mem_product, Finset.mem_Icc] at hp
    exact Nat.dvd_factorial hp.2.1 (hp.2.2.trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · obtain ⟨frame_derivative_formula, -, hn, -, hi⟩ := h.fibre x
    by_contra! h0
    obtain ⟨h1, h2, -⟩ := integrally_closed_curve ℂ g (C x) h.pos frame_derivative_formula
    refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
    simp only [tail_index_range, Finset.mem_product, Finset.mem_Icc] at hp
    have := h0 (p.1, p.2.toNat) (by
      simp only [grid_index_set, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨by omega, by omega, Int.toNat_le.2 (by exact_mod_cast hp.2.2)⟩)
    rwa [Int.toNat_of_nonneg (by omega)] at this

theorem main_result_assembled_from_four_hypotheses (f_is_additive : entropy_admissibility) (integrally_closed_curve : integrally_closed_curve_properties) (sigma_tendsto_at_top : main_approximation_statement_integral_covering_and_lifting) (pullback_uniqueness : constant_coefficient_on_domain) : logarithmic_growth_bound_resolution_approximation_system := by
  intro g n S₀ X _ U C ψ hg hU hψ infimum_related_value group_convolution_form height_bounds_all
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨C', hC', cubic_diophantine_bound_for_helper_fn⟩ : ∃ C' : X → step_function_structure_matrix_step_filtration_foundations ℂ g, (∀ x ∈ U.Ω, C' x = C x) ∧ ∀ x, ∃ y ∈ U.Ω, C' x = C y :=
    ⟨fun x => if x ∈ U.Ω then C x else C x₀, fun x hx => if_pos hx, fun x => by
      by_cases hx : x ∈ U.Ω
      exacts [⟨x, hx, if_pos hx⟩, ⟨x₀, hx₀, if_neg hx⟩]⟩
  have flat_case_split : good_covering_structure U C' S₀ ψ := by
    refine ⟨hg, fun x => ?_, fun j w => (f_is_additive.weakly_differentiable_of_norm_bounded n X U hU.1).2.2.1 _ _ (infimum_related_value j w) fun x hx => ?_, hψ,
      fun σ hσ => ?_⟩
    · obtain ⟨y, hy, e⟩ := cubic_diophantine_bound_for_helper_fn x
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := group_convolution_form y hy
      exact e ▸ ⟨h1, h2, h3, h4, h5⟩
    · simp only [hC' x hx]
    · obtain ⟨N, e, D, hD, ho⟩ := height_bounds_all σ hσ
      exact ⟨N, e, D, hD.congr (hσ.1.mono fun s hs => hC' _ hs.2), ho⟩
  refine ⟨fun ε hε => ?_, ?_⟩
  · cases n with
    | zero => exact trivial_domain hU _
    | succ n =>
      refine pointwise_eq (sigma_tendsto_at_top n g _ X U C' S₀ ψ _ hU flat_case_split (substitution_congr_from_data integrally_closed_curve flat_case_split) ε hε) fun x hx => ?_
      rw [Nat.cast_smul_eq_nsmul]
      simp only [Pi.add_apply, Pi.sub_apply, log_of_component_equals_integral, hC' x hx]
  · rintro rfl hle -
    exact ⟨C' x₀, fun x hx => hC' x hx ▸ pullback_uniqueness g X U C' S₀ ψ hU flat_case_split hle x hx x₀ hx₀⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
