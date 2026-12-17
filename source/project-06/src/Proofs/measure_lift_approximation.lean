module

public import Proofs.frobenius_weighted_sandwich
import Proofs.matrix_rank_kernel_bounds

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace full_setup_structure
variable (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)
theorem meet_distributes_over_map (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.computable_with_exp_bound S.P ≤ Z') :
    S.sub_with_lift t (Z ⊓ Z') = S.sub_with_lift t Z ⊓ S.sub_with_lift t Z' := by
  rw [sub_with_lift, S.m.lift_inf Z Z' (S.trace_divisibility_bounded_by_vertical_submodule.trans h), (rank_volume_bound.matrix_induced_galois_connection S.evaluated_function).u_inf, inf_inf_distrib_left]
  rfl
theorem card_eq_ncard_of_weighted_sum : (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) : ℝ) =
    (weighted_finsupp_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => rank_volume_bound.mem_ball_iff_series_lt.symm))

private theorem span_relation_weighted_sum_generators.nonneg_s {S : full_setup_structure dep} {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ} (h : S.span_relation_weighted_sum_generators t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

private theorem lift_measure_two_sided_bound_frobenius_weighted_sandwich_2 {Z : S.Ω.Sub Unit} (h : S.X.computable_with_exp_bound S.P ≤ Z) :
    log_cubed_bound (Z ⊓ S.X.M S.P) - log_cubed_bound (S.X.kernel_sub S.P) ≤ log_cubed_bound (S.m.lift Z) ∧
      log_cubed_bound (S.m.lift Z) ≤ log_cubed_bound (Z ⊓ S.X.M S.P) - log_cubed_bound (S.X.kernel_sub S.P) + 2 * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  have lower := S.m.lift_bound_3 Z
  have upper := S.m.valuation_linear_upper_bound Z
  rw [inf_eq_right.2 (S.trace_divisibility_bounded_by_vertical_submodule.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) ≤ S.P.ε * (2 * S.X.relative_measure_of_cell_submodule S.P) :=
    mul_le_mul (by nlinarith [rank_volume_bound.epsilon_le_one_rank_volume_bound S]) S.r_delta_pow_card_le_two_x
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.delta_at_least_eight]) _)) hε.le
  exact ⟨lower, by linarith⟩

private theorem diameter_as_measure_difference : S.X.relative_measure_of_cell_submodule S.P = log_cubed_bound (S.X.M S.P) - log_cubed_bound (S.X.computable_with_exp_bound S.P) := by
  rw [main_structure_unitary_approximation_setup.relative_measure_of_cell_submodule, valued_lattice.rel, inf_eq_right.2 S.x_bound_le_m]
  rfl
end full_setup_structure

theorem card_sum_le_nq_pow_100 (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.span_relation_weighted_sum_generators t C₀ →
    |Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) * log_cubed_bound (S.stab_sup_pi t) - S.X.relative_measure_of_cell_submodule S.P| ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  obtain ⟨C, hC, count⟩ := rank_volume_bound.exists_constant_volume_ncard_bound dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.nonneg_s
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.x_eval_volume_approx_bound
  have radius_volume_bound_2 := rank_volume_bound.radius_times_volume_bound S
  have hε := S.ok.ε_pos
  have hε₁ := rank_volume_bound.epsilon_le_one_rank_volume_bound S
  have hr := S.ok.r_pos
  have hm : 0 ≤ log_cubed_bound (S.stab_sup_pi t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.card_eq_ncard_of_weighted_sum]
  set V := volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have h_e_eq_zero : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.weighted_product_of_powers * log_cubed_bound (S.stab_sup_pi t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.weighted_product_of_powers * log_cubed_bound (S.stab_sup_pi t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.weighted_product_of_powers * log_cubed_bound (S.stab_sup_pi t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * (S.P.ε * (2 * S.X.relative_measure_of_cell_submodule S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left radius_volume_bound_2 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have ring_hom_vanishing_coefficient := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

private theorem pow_join_lift_measure_bound (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.span_relation_weighted_sum_generators t C₀ →
    log_cubed_bound (⊤ : S.m.N.Sub Unit) - log_cubed_bound (((S.stab_sup_pi t).pow _).sub_matrix_map S.evaluated_function ⊔ S.m.lift (S.X.computable_with_exp_bound S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  obtain ⟨C, hC, count⟩ := rank_volume_bound.volume_lower_bound_for_sieve dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.nonneg_s
  have image := rank_volume_bound.main_rank_inequality S t ht.high
  have top := (S.lift_measure_two_sided_bound_frobenius_weighted_sandwich_2 (le_top (a := S.X.computable_with_exp_bound S.P))).2
  have witt_index_pair_witt_vector_ghost_component_ball_bounds := (S.lift_measure_two_sided_bound_frobenius_weighted_sandwich_2 le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.x_bound_le_m] at witt_index_pair_witt_vector_ghost_component_ball_bounds
  have l₂ := (abs_le.1 S.x_eval_volume_approx_bound).2
  have radius_volume_bound_2 := rank_volume_bound.radius_times_volume_bound S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have main_conjunction_third_group_holds : 0 ≤ log_cubed_bound (S.stab_sup_pi t) - log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap) := sub_nonneg.2 (val_strictMono_x.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.weighted_product_of_powers * (log_cubed_bound (S.stab_sup_pi t) - log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low main_conjunction_third_group_holds
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * (S.P.ε * (2 * S.X.relative_measure_of_cell_submodule S.P)) := by gcongr
  linarith [S.diameter_as_measure_difference]

theorem restricted_lift_measure_approximation (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.span_relation_weighted_sum_generators t C₀ → ∀ Z, S.X.computable_with_exp_bound S.P ≤ Z → Z ≤ S.X.M S.P →
    |log_cubed_bound (S.sub_with_lift t Z) - (log_cubed_bound Z - log_cubed_bound (S.X.computable_with_exp_bound S.P))| ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := card_sum_le_nq_pow_100 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, h_tot⟩ := pow_join_lift_measure_bound dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have distance_p1X_2L := h_tot S (hS.trans (min_le_right ..)) t ht
  have depends_on_union_smul := rank_volume_bound.rank_difference_formula_rank_volume_bound S.evaluated_function ((S.stab_sup_pi t).pow _) (S.m.lift Z)
  have below := val_strictMono_x.monotone (sup_le_sup_left (S.m.mono hO) (((S.stab_sup_pi t).pow _).sub_matrix_map S.evaluated_function))
  have above := val_strictMono_x.monotone (le_top (a := ((S.stab_sup_pi t).pow _).sub_matrix_map S.evaluated_function ⊔ S.m.lift Z))
  obtain ⟨u₁, sum_problem_instance_parameters⟩ := S.lift_measure_two_sided_bound_frobenius_weighted_sandwich_2 (le_top (a := S.X.computable_with_exp_bound S.P))
  obtain ⟨z₁, z₂⟩ := S.lift_measure_two_sided_bound_frobenius_weighted_sandwich_2 hO
  rw [S.m.lift_top, top_inf_eq] at u₁ sum_problem_instance_parameters
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [entropy_pow_eq_card_mul] at depends_on_union_smul
  have pos : 0 ≤ C₂ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.x_positive_frobenius_weighted_sandwich.le
  rw [full_setup_structure.sub_with_lift, abs_le]
  constructor <;> linarith [S.diameter_as_measure_difference]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
