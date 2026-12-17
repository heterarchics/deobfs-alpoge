import Proofs.volume_counting_bound

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

section section_name_19
variable {B : Type} [Fintype B]

theorem volume_real_monotone_bound {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (valuation_subring_closure_valuation_geometric_conditions τ c' N') ≤ volume.real (valuation_subring_closure_valuation_geometric_conditions τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let tail_span : Set (B → ℝ) := (fun x => x + e) ⁻¹' valuation_subring_closure_valuation_geometric_conditions τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have h_integrable_4 : volume tail_span = volume (valuation_subring_closure_valuation_geometric_conditions τ c N) := measure_preimage_add_right _ _ _
  have volume_real_thin_eq : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : valuation_subring_closure_valuation_geometric_conditions τ c' N' ⊆ tail_span ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (simplex_coordinates_bounded τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (tail_span ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (h_integrable_4 ▸ simplex_volume_finite τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (valuation_subring_closure_valuation_geometric_conditions τ c' N') ≤ volume.real (tail_span ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real tail_span + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [volume_real_thin_eq, measureReal_def, h_integrable_4, measureReal_def]

theorem volume_real_lower_bound [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (simplex_x B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have boolean_component_weight := cube_volume_lower_bound (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

end section_name_19

theorem nonneg_pair_correlation_complexity (b : ℕ) : 0 ≤ base_exp_two_b_pow_b b := by unfold base_exp_two_b_pow_b; positivity

theorem hypothesis_a_volume_growth_bound : hypothesis_a_is_volume_growth_bound := by
  intro B _ N s hN hs hsN
  unfold base_exp_two_b_pow_b
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : simplex_x B (N + s) ⊆ simplex_x B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (simplex_volume_finite _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volume_real_monotone_bound (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (volume_real_lower_bound hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volume_real_monotone_bound (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (volume_real_lower_bound hN hs hsN))

theorem volume_growth_bound_implies_counting_volume_sandwich : implication_volume_growth_to_counting_sandwich := by
  intro realized_L_lipschitz ι _ _ dep S
  have hC := nonneg_pair_correlation_complexity (term_ajacic dep)
  have corollary_Q : (0 : ℝ) ≤ (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨weighted_finsupp_ncard_lower_bound (rank_volume_bound.q_pow_ge_one S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.ratio_pos_x
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.equiv_preserves_discriminant ▸ S.delta_at_least_eight
  have h_b_le_n : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) / S.P.N ≤
      (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have h_card_bound : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (h_b_le_n.trans (rank_volume_bound.card_times_epsilon_le_one_hundredth S))
    linarith
  refine (weighted_finsupp_ncard_upper_bound (rank_volume_bound.q_pow_ge_one S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [rank_volume_bound.zero_function_measure_eq (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((realized_L_lipschitz (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) _ _ hN corollary_Q h_card_bound).1.trans ?_) S.weighted_product_of_powers_positive.le
  unfold combined_param
  rw [mul_assoc]
  gcongr

theorem volume_growth_bound_implies_volume_approximation_existence : implication_volume_growth_to_approximation_existence := by
  intro realized_L_lipschitz ι _ _ dep S
  have hC := nonneg_pair_correlation_complexity (term_ajacic dep)
  have corollary_Q : (0 : ℝ) ≤ (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℕ) : ℝ) with b_def_3
  set s := 4 * b * S.P.Δ with hs
  have hN := S.ratio_pos_x
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.equiv_preserves_discriminant]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [rank_volume_bound.card_times_epsilon_le_one_hundredth S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (S.P.N - s)) ≤
      volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) :=
    simplex_volume_monotone le_rfl (by linarith)
  refine ⟨volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (S.P.N - s)),
    weighted_finsupp_ncard_lower_bound (rank_volume_bound.q_pow_ge_one S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (realized_L_lipschitz (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : base_exp_two_b_pow_b (term_ajacic dep) * (s / (S.P.N - s)) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (S.P.N - s)) ≤
      base_exp_two_b_pow_b (term_ajacic dep) * (8 * b * S.P.ε) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) := by gcongr
  have e : scaled_exp_8b (term_ajacic dep) = base_exp_two_b_pow_b (term_ajacic dep) * (8 * b) := rfl
  rw [e]
  linarith

theorem volume_growth_bound_implies_shifted_volume_bound : implication_volume_growth_to_shifted_volume_bound := by
  intro realized_L_lipschitz ι _ _ dep S τ c hτ
  have hC := nonneg_pair_correlation_complexity (term_ajacic dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.delta_at_least_eight]
  have hε := S.ok.ε_pos
  have approximating_set := (realized_L_lipschitz (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N (4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) S.ratio_pos_x
    (by positivity) (by linarith [valuation_counting_bounds.card_delta_bound_valuation_counting_bounds_2 S, S.ratio_pos_x])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := by
    rw [S.ok.equiv_preserves_discriminant, div_eq_iff S.ratio_pos_x.ne']
    ring
  rw [ratio] at approximating_set
  have eval_polynomial_in_mv := mul_le_mul_of_nonneg_left approximating_set S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (valuation_counting_bounds.radius_volume_bound S)
    (show 0 ≤ base_exp_two_b_pow_b (term_ajacic dep) * (4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) by positivity)
  have e : scaled_exp_8b_alt (term_ajacic dep) = 8 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * base_exp_two_b_pow_b (term_ajacic dep) := rfl
  rw [e]
  unfold valuation_counting_bounds.flat_energy
  linarith

theorem shifted_volume_bound_implies_solution_count_bound : implication_shifted_volume_to_solution_count_bound := by
  intro approximating_set ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ scaled_exp_8b_alt (term_ajacic dep) := by
    unfold scaled_exp_8b_alt; have := nonneg_pair_correlation_complexity (term_ajacic dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.x_positive_frobenius_weighted_sandwich
  have count := mul_le_mul_of_nonneg_right (weighted_finsupp_ncard_upper_bound (w := fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2)
    (fun β => rank_volume_bound.q_pow_ge_one S _) hτ.1 c S.P.N) (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 (S.stab_sup_pi t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (valuation_counting_bounds.ratio_approximation h)).2 (measureReal_nonneg (μ := volume)
    (s := valuation_subring_closure_valuation_geometric_conditions τ (c + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) (S.P.N + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))))
  have wide : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * 1 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (Nat.cast_nonneg _)
  have of_target := (valuation_counting_bounds.counting_function_monotone S τ hc (N₁ := S.P.N + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) (by linarith)).trans
    (approximating_set dep S τ c' hτ)
  have small : scaled_exp_8b_alt (term_ajacic dep) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P ≤ scaled_exp_8b_alt (term_ajacic dep) * 1 * S.X.relative_measure_of_cell_submodule S.P := by
    gcongr; exact valuation_counting_bounds.epsilon_le_one_rank_volume_bound S
  have bound : valuation_counting_bounds.flat_energy S τ (c + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))
      (S.P.N + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) ≤ (2 + scaled_exp_8b_alt (term_ajacic dep)) * S.X.relative_measure_of_cell_submodule S.P := by
    linarith [valuation_counting_bounds.counting_at_N_bound S τ c']
  have eval_polynomial_in_mv := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold bound_with_abs_C0
  unfold valuation_counting_bounds.flat_energy valuation_counting_bounds.complexity_card_filter full_setup_structure.weighted_product_of_powers at *
  rw [val_unfold] at count
  linarith

end bounded_height_framework.E.pair_correlation_complexity
