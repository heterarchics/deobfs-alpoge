import Proofs.bounded_growth_main_bundle

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size

open Set Filter Topology Metric
open integral_covering_and_lifting (small integrally_closed_curve_properties)
open diophantine_approximation_main_3 (reindexed_matrix_det to_nat_primrec positive_definite_integral_identity)
open integral_covering_and_lifting (small integrally_closed_curve_properties)
open diophantine_approximation_main_3 (reindexed_matrix_det to_nat_primrec positive_definite_integral_identity)

namespace meromorphic_extensionality

theorem local_agreement_meromorphic_extensionality {g n N : ℕ} {e : ℤ} {M M₁ D : ℂ → extended_curve_data ℂ g n} (h : full_reduction_structure_axioms M N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), M₁ s = M s) : full_reduction_structure_axioms M₁ N e D := by
  obtain ⟨hN, r, hr, hd, frame_derivative_formula, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → M₁ (s ^ N) = M (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun p => (hd p).mono hsub,
    fun s hs => frame_derivative_formula s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (sdiff_subset_sdiff_left hsub)).congr fun s hs => ?_,
    fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem pointwise_eq {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {β β' : X → ℝ}
    (h : U.algebraic_independence_bounding β) (he : ∀ x ∈ U.Ω, β x = β' x) : U.algebraic_independence_bounding β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by
    simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem trivial_domain {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X 0} (hU : U.connected_branch_chart)
    (β : X → ℝ) : U.algebraic_independence_bounding β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1,
    ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩, fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by
      rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

theorem meromorphic_function_extensionality {g n : ℕ} {M M' : extended_curve_data ℂ g n} (hg : M.cardinality_delta_norm_bounds = M'.cardinality_delta_norm_bounds)
    (he : ∀ p, M.indicator_map p = M'.indicator_map p) : M = M' := by
  obtain ⟨⟨S, f⟩, v⟩ := M
  obtain ⟨⟨S', f'⟩, v'⟩ := M'
  simp only at hg
  subst hg
  have hf : f = f' := by
    funext j
    ext m
    have := he (Sum.inl (j, m + j))
    simpa [extended_curve_data.indicator_map, integral_covering_and_lifting.step_function_structure_matrix_step_filtration_foundations.c] using this
  have frame_derivative_formula : v = v' := by
    funext i j
    exact he (Sum.inr (i, j))
  subst hf
  subst frame_derivative_formula
  rfl

theorem k_dives_small_g {g n : ℕ} (p : index_type_resolution_approximation_system n) (hp : p ∈ (full_index_range g n).filter fun p => 0 < p.masked_perturbed_ratio_flat_main_constructions) :
    p.masked_perturbed_ratio_flat_main_constructions.toNat ∣ small g := by
  have hB : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 4 * g + 1 ≤ (4 * g + 2) ^ 2 := by nlinarith
  rw [Finset.mem_filter] at hp
  obtain ⟨hp, hw⟩ := hp
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · rw [full_index_range, Finset.inl_mem_disjSum, integral_covering_and_lifting.full_index_range, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inl] at hw ⊢
    have exists_lift_with_decomposition : w ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; exact hp.2.2
    have := Int.toNat_le.2 exists_lift_with_decomposition
    exact Nat.dvd_factorial (by omega) (by omega)
  · rw [full_index_range, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inr, Int.toNat_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)

end meromorphic_extensionality

theorem meromorphic_extensionality : full_chain_implies_logarithmic_growth_bound := by
  intro f_is_additive main_hypothesis_bundle_assembled defect_at_b sigma_tendsto_at_top constant g n k S₀ X _ U M ψ hg hU hψ infimum_related_value group_convolution_form height_bounds_all
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  let M' : X → extended_curve_data ℂ g n := fun x => if x ∈ U.Ω then M x else M x₀
  have hM' : ∀ x ∈ U.Ω, M' x = M x := fun x hx => by simp [M', hx]
  have cubic_diophantine_bound_for_helper_fn : ∀ x, (M' x).period_matrix_structure S₀ ∧ IsIntegrallyClosed (M' x).ring := fun x => by
    by_cases hx : x ∈ U.Ω
    · rw [hM' x hx]; exact group_convolution_form x hx
    · have e : M' x = M x₀ := by simp [M', hx]
      rw [e]; exact group_convolution_form x₀ hx₀
  have h_j_related : ∀ p, U.polynomial_growth_holomorphic fun x => (M' x).indicator_map p := fun p =>
    (f_is_additive.weakly_differentiable_of_norm_bounded k X U hU.1).2.2.1 _ _ (infimum_related_value p) fun x hx => by simp only [hM' x hx]
  have h_intro_b : ∀ σ, U.power_series_interpolation_condition σ → ∃ N e D, full_reduction_structure_axioms (M' ∘ σ) N e D ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (-e / N) := by
    intro σ hσ
    obtain ⟨N, e, D, hD, ho⟩ := height_bounds_all σ hσ
    exact ⟨N, e, D, meromorphic_extensionality.local_agreement_meromorphic_extensionality hD (hσ.1.mono fun s hs => hM' _ hs.2), ho⟩
  have diagram_commutes : ∀ C : structure_with_polynomial_data X 1, C.valid_branch_chart → (∀ f, U.polynomial_growth_holomorphic f → C.polynomial_growth_holomorphic f) →
      (∀ σ, C.power_series_interpolation_condition σ → U.power_series_interpolation_condition σ) →
        bounded_growth_condition_main_theorem_bundle C ψ (fun p x => (M' x).indicator_map p) (fun p => p.masked_perturbed_ratio_flat_main_constructions.toNat) (∑ i ∈ S₀, i) :=
    fun C hC hm ha => defect_at_b g n S₀ X C M' ψ hg hC (fun p => hm _ (h_j_related p)) cubic_diophantine_bound_for_helper_fn
      fun σ hσ => h_intro_b σ (ha σ hσ)
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain _ | k := k
    · exact meromorphic_extensionality.trivial_domain hU _
    have hnz : ∀ x ∈ U.Ω, ∃ p ∈ (full_index_range g n).filter (fun p => 0 < p.masked_perturbed_ratio_flat_main_constructions),
        (fun p x => (M' x).indicator_map p) p x ≠ 0 := by
      intro x hx
      simp only [hM' x hx]
      obtain ⟨⟨⟨frame_derivative_formula, -, hn, -⟩, -⟩, hi⟩ := group_convolution_form x hx
      by_contra! h0
      obtain ⟨h1, h2, -⟩ := main_hypothesis_bundle_assembled.integrally_closed_curve ℂ g (M x).tostep_function_structure_matrix_step_filtration_foundations hg frame_derivative_formula
      refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
      simp only [integral_covering_and_lifting.tail_index_range, Finset.mem_product, Finset.mem_Icc] at hp
      have := h0 (Sum.inl p) (Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_Icc.2 ⟨by omega, hp.2.2⟩⟩),
        by simp only [index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions, Sum.elim_inl]; omega⟩)
      simpa [extended_curve_data.indicator_map] using this
    refine meromorphic_extensionality.pointwise_eq (sigma_tendsto_at_top k (small g) (∑ i ∈ S₀, i) X (index_type_resolution_approximation_system n) U ψ
      (fun p x => (M' x).indicator_map p) (fun p => p.masked_perturbed_ratio_flat_main_constructions.toNat)
      ((full_index_range g n).filter fun p => 0 < p.masked_perturbed_ratio_flat_main_constructions) hU hψ h_j_related (Nat.factorial_pos _)
      meromorphic_extensionality.k_dives_small_g hnz diagram_commutes ε hε) fun x hx => ?_
    simp only [Pi.add_apply, Pi.sub_apply, extended_curve_data.top_val, hM' x hx]
  · rintro rfl hle -
    have hc := constant (∑ i ∈ S₀, i) X (index_type_resolution_approximation_system n) U ψ (fun p x => (M' x).indicator_map p)
      (fun p => p.masked_perturbed_ratio_flat_main_constructions.toNat) hU h_j_related (defect_at_b g n S₀ X U M' ψ hg hU.1 h_j_related cubic_diophantine_bound_for_helper_fn h_intro_b) hle
    refine ⟨M x₀, fun x hx => meromorphic_extensionality.meromorphic_function_extensionality ?_ fun p => ?_⟩
    · exact (group_convolution_form x hx).1.1.2.2.2.trans (group_convolution_form x₀ hx₀).1.1.2.2.2.symm
    · simpa only [hM' x hx, hM' x₀ hx₀] using hc p x hx x₀ hx₀

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size
