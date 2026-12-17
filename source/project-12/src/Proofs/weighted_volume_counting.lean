module

public import Proofs.g_invariant_measurable

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : full_setup_structure dep)

def flat_energy (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (valuation_subring_closure_valuation_geometric_conditions τ c N')
def complexity_card_filter (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c : ℝ) : ℝ := (weighted_finsupp_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def nnreal_weighted_index (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem card_eps_product_le_one : 100 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) ≤ 1 := by linarith [S.ok.epsilon_upper_bound_one_over_hundred, S.ok.ε_pos]
theorem epsilon_le_one_rank_volume_bound : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.epsilon_upper_bound_one_over_hundred, S.ok.ε_pos]
theorem counting_function_nonneg_valuation_counting_bounds (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c N' : ℝ) : 0 ≤ flat_energy S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem counting_function_monotone (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : flat_energy S τ c N₁ ≤ flat_energy S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (simplex_volume_monotone hc hN) S.ok.r_pos.le
theorem radius_volume_bound : S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤ 2 * S.X.relative_measure_of_cell_submodule S.P := by
  have pos : 0 ≤ S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) := counting_function_nonneg_valuation_counting_bounds S 0 0 _
  have of_target := (abs_le.1 S.x_eval_volume_approx_bound).1
  nlinarith [card_eps_product_le_one S]
theorem counting_at_N_bound (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c : ℝ) : flat_energy S τ c S.P.N ≤ 2 * S.X.relative_measure_of_cell_submodule S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (simplex_volume_finite _ _ _)) S.ok.r_pos.le) (radius_volume_bound S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem measure_real_part_approximation (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c : ℝ) : |(product_gaussian_measure (alg_hom_rename dep) S.κ).real (S.P.second_component_in_G (valuation_subring_closure_valuation_geometric_conditions τ c S.P.N)) - flat_energy S τ c S.P.N| ≤
    20 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  have flat := S.ok.h_meas_bound _ (simplex_is_measurable τ c S.P.N) fun x hx β =>
    ⟨(simplex_coordinates_bounded τ c _ x hx β).1, by linarith [(simplex_coordinates_bounded τ c _ x hx β).2, S.ratio_pos_x]⟩
  have pos : 0 ≤ 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (counting_at_N_bound S τ c) pos).trans_eq (by ring))

theorem threshold_exists (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : full_setup_structure dep) (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c : ℝ), nnreal_weighted_index τ →
    flat_energy S τ (c + 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) ≤
      flat_energy S τ c S.P.N + C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  obtain ⟨C, hC, realized_L_lipschitz⟩ := uniform_volume_growth_constant (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  refine ⟨8 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.delta_at_least_eight]
  have hε := S.ok.ε_pos
  have approximating_set := (realized_L_lipschitz S.P.N (4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) S.ratio_pos_x (by positivity)
    (by linarith [card_delta_bound_valuation_counting_bounds_2 S, S.ratio_pos_x])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ / S.P.N = 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := by
    rw [S.ok.equiv_preserves_discriminant, div_eq_iff S.ratio_pos_x.ne']
    ring
  rw [ratio] at approximating_set
  have eval_polynomial_in_mv := mul_le_mul_of_nonneg_left approximating_set S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (radius_volume_bound S)
    (show 0 ≤ C * (4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) by positivity)
  unfold flat_energy
  linarith

variable {S} {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ}
theorem ratio_approximation (h : S.span_relation_weighted_sum_generators t C₀) : |S.weighted_product_of_powers * log_cubed_bound (S.stab_sup_pi t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)

theorem counting_weight_upper_bound (h : S.span_relation_weighted_sum_generators t C₀) {τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ} (hτ : nnreal_weighted_index τ) (c : ℝ) :
    flat_energy S τ c S.P.N ≤ complexity_card_filter S τ c * log_cubed_bound (S.stab_sup_pi t) + 2 * |C₀| * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  have count := mul_le_mul_of_nonneg_right (weighted_finsupp_ncard_lower_bound (w := fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2)
    (fun β => q_pow_ge_one S _) (fun β => (hτ.1 β).1) c S.P.N) (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 (S.stab_sup_pi t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (ratio_approximation h)).1
    (measureReal_nonneg (μ := volume) (s := valuation_subring_closure_valuation_geometric_conditions τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (counting_at_N_bound S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold flat_energy complexity_card_filter full_setup_structure.weighted_product_of_powers at *
  rw [val_unfold] at count
  linarith

theorem weighted_counting_comparison (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : full_setup_structure dep) t, S.span_relation_weighted_sum_generators t C₀ →
    ∀ (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c c' : ℝ), nnreal_weighted_index τ → c + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤ c' + 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ →
      complexity_card_filter S τ c * log_cubed_bound (S.stab_sup_pi t) ≤ flat_energy S τ c' S.P.N + C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  obtain ⟨C, hC, approximating_set⟩ := threshold_exists dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.x_positive_frobenius_weighted_sandwich
  have count := mul_le_mul_of_nonneg_right (weighted_finsupp_ncard_upper_bound (w := fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2)
    (fun β => q_pow_ge_one S _) hτ.1 c S.P.N) (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 (S.stab_sup_pi t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (ratio_approximation h)).2 (measureReal_nonneg (μ := volume)
    (s := valuation_subring_closure_valuation_geometric_conditions τ (c + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) (S.P.N + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))))
  have wide : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * 1 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (Nat.cast_nonneg _)
  have of_target := (counting_function_monotone S τ hc (N₁ := S.P.N + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) (by linarith)).trans (approximating_set S τ c' hτ)
  have small : C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P ≤ C * 1 * S.X.relative_measure_of_cell_submodule S.P := by gcongr; exact epsilon_le_one_rank_volume_bound S
  have bound : flat_energy S τ (c + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) (S.P.N + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) ≤ (2 + C) * S.X.relative_measure_of_cell_submodule S.P := by
    linarith [counting_at_N_bound S τ c']
  have eval_polynomial_in_mv := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold flat_energy complexity_card_filter full_setup_structure.weighted_product_of_powers at *
  rw [val_unfold] at count
  linarith

variable (S)
theorem mem_ball_iff_series_lt (ω : ι → ℝ) (c : ℝ) (a : graded_ideal_witt_constructions.grid_index_type dep) :
    a ∈ weighted_finsupp_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p 1 a < S.P.N ∧ graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω a ≤ c := by
  have := prime_pos S
  simp only [weight_decompose_as_singleton_sum, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity

theorem volume_finrank_product (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (b : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N)) :
    log_cubed_bound (S.submodule_from_submodule t b) = Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) b * log_cubed_bound (S.stab_sup_pi t) := by
  rw [full_setup_structure.submodule_from_submodule, smul_submodule_rank, LinearEquiv.finrank_map_eq]

theorem submodule_volume_monotone (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) {b b' : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N)} (h : b ≤ b') :
    S.submodule_from_submodule t b ≤ S.submodule_from_submodule t b' := smul_submodule_le_iff_unitary_approximation_setup_2.2 fun v boolean_component_weight => smul_submodule_le_iff_unitary_approximation_setup_2.1 le_rfl v (Submodule.map_mono h boolean_component_weight)

theorem threshold_function_monotone_valuation_counting_bounds (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.submodule_from_integer_weights_linear z T θ ≤ S.submodule_from_integer_weights_linear z T θ' := by
  rw [full_setup_structure.submodule_from_integer_weights_linear, full_setup_structure.submodule_from_integer_weights_linear, ← S.h.dist.lifting_bound _ S.N_leq_prime, ← S.h.dist.lifting_bound _ S.N_leq_prime]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))

theorem finrank_equals_counting (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) (S.submodule_from_integer_weights_linear z T θ) : ℝ) = complexity_card_filter S (fun β => finset_sum_zf (gen_set_at_j dep T) β) θ := by
  rw [full_setup_structure.submodule_from_integer_weights_linear, graded_ideal_witt_constructions.finrank_bounded_with_threshold, complexity_card_filter]
  simp only [truncation_coefficient_identity]
  exact congrArg (fun s : Set (graded_ideal_witt_constructions.grid_index_type dep) => (s.ncard : ℝ)) (Set.ext fun a => (mem_ball_iff_series_lt S _ θ a).symm)

theorem card_le_finrank_plus_weighted_count (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (connected_decomposition_group_action S.p dep S.P.N) : ℝ) ≤
    Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) (S.submodule_from_real_weights_linear ω γ) + complexity_card_filter S (fun β => ω β.1.1) γ := by
  have fin := weighted_finsupp_set_finite (w := fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) fun β => q_pow_ge_one S _
  have total := mem_ball_iff_series_lt S 0 0
  rw [S.card_eq_ncard_of_weighted_sum, full_setup_structure.submodule_from_real_weights_linear, graded_ideal_witt_constructions.finrank_bounded_lower_threshold, complexity_card_filter, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (mem_ball_iff_series_lt S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [weight_decompose_as_singleton_sum]⟩

theorem weighted_count_nonempty_bound_applied {T : Finset ι} (h : (gen_set_at_j dep T).Nonempty) : nnreal_weighted_index fun β => (finset_sum_zf (gen_set_at_j dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [finset_sum_zf, hβ]⟩
  by_cases h : β ∈ gen_set_at_j dep T <;> simp [finset_sum_zf, h]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
