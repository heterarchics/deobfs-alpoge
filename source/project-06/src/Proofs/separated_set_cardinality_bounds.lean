import Proofs.volume_counting_bound
import Proofs.box_set_digit_weight
import Proofs.submodule_relation_properties_2
import Proofs.matrix_rank_kernel_bounds

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

namespace separated_set_cardinality_bounds
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.box_set_digit_bounds
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : full_setup_structure dep)

theorem norm_difference_bound_for_two_indices {t t' : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (ht : t ∈ canonical_chain (digit_weight S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ canonical_chain (digit_weight S) (3 * S.P.Δ) S.P.Δ) : log_cubed_bound (S.stab_sup_pi t) - log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap) ≤ log_cubed_bound (S.stab_sup_pi t') := by
  rw [ghost_box_membership_iff (digit_weight_ge_one S)] at ht ht'
  have pos : ∀ β, 0 < digit_weight S β := fun β => one_pos.trans_le (digit_weight_ge_one S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.cell_monotone t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.ceiling_of_N * digit_weight S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, delta_bound_box_set_digit_bounds S, S.delta_at_least_eight, show S.P.N ≤ S.ceiling_of_N from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.ceiling_of_N := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem sum_of_norms_equals_global_norm (a : ℝ) :
    ∑ t ∈ canonical_chain (digit_weight S) a S.P.Δ, log_cubed_bound (S.stab_sup_pi t) = log_cubed_bound (S.m.a.G.sub_2 (digit_set_box_set_digit_bounds S a)) := by
  simpa only [top_inf_eq] using (measure_decomposition_box_set_digit_bounds_2 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem meet_norm_sum_upper_bound_separated_set_cardinality_bounds : ∑ t ∈ canonical_chain (digit_weight S) (2 * S.P.Δ) S.P.Δ, log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap) ≤
    5 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  simp only [inf_comm _ S.psi_bot_comap]
  rw [← measure_decomposition_box_set_digit_bounds_2 S.mulLeft_eq_supr_implies_isMulIndependent]
  refine le_trans (rank_mono_x (inf_le_inf_left _ (S.m.a.G.fixed_points_monotone ?_))) S.kernel
  intro d hd _ β
  linarith [(digit_set_value_bounds hd β).2, delta_bound_box_set_digit_bounds S, S.delta_at_least_eight, show S.P.N ≤ S.ceiling_of_N from Nat.le_ceil _]

theorem cardinality_upper_bound_separated_set_cardinality_bounds {a : ℝ} (ha : 0 ≤ a) : (canonical_chain (digit_weight S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers := by
  refine (lattice_box_card_upper_bound (digit_weight_ge_one S) ha (by linarith [S.delta_at_least_eight])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (delta_plus_s_pow_upper_bound (by linarith [S.delta_at_least_eight]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.sigma_tendsto_at_top]) (by linarith [product_bound_c_times_three_Q_pow_thirteen S, card_L_nonneg S, S.ok.ε_pos])) S.weighted_product_of_powers_positive.le

theorem cardinality_lower_bound_separated_set_cardinality_bounds {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers ≤
      (canonical_chain (digit_weight S) a S.P.Δ).card := by
  refine le_trans ?_ (lattice_box_card_lower_bound (digit_weight_ge_one S) ha (by linarith [S.delta_at_least_eight]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (delta_minus_s_pow_lower_bound _ (by linarith [S.delta_at_least_eight]) (by linarith [epsilon_upper_bound_one_over_hundred S])
    (by linarith [S.ok.sigma_tendsto_at_top])) S.weighted_product_of_powers_positive.le

theorem exists_near_optimal_element {η : ℝ} (hη : η = (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) :
    ∃ t ∈ canonical_chain (digit_weight S) (2 * S.P.Δ) S.P.Δ, |log_cubed_bound (S.stab_sup_pi t) - S.P.r / S.weighted_product_of_powers| ≤ 5 * η * (S.P.r / S.weighted_product_of_powers) ∧
      log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap) ≤ 5 * η * (S.P.r / S.weighted_product_of_powers) := by
  have hΔ := S.delta_at_least_eight
  have hN := delta_bound_box_set_digit_bounds S
  have hb := product_bound_c_times_three_Q_pow_thirteen S
  have hb₀ := card_L_nonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers := mul_pos (pow_pos (by linarith) _) S.weighted_product_of_powers_positive
  have total : S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers * (S.P.r / S.weighted_product_of_powers) =
      S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by field_simp [S.weighted_product_of_powers_positive.ne']
  have up : 1 + 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers) ≤ (canonical_chain (digit_weight S) a S.P.Δ).card :=
    fun a ha => by linarith [cardinality_lower_bound_separated_set_cardinality_bounds S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine dual_main_dichotomy (T₂ := canonical_chain (digit_weight S) (3 * S.P.Δ) S.P.Δ) (m := fun t => log_cubed_bound (S.stab_sup_pi t))
    (k := fun t => log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap)) hV (div_pos S.ok.r_pos S.weighted_product_of_powers_positive) (by linarith) (by linarith) hε
    (by linarith) (fun _ => rank_nonneg_matrix_rank_submodule _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => norm_difference_bound_for_two_indices S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [cardinality_upper_bound_separated_set_cardinality_bounds S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_of_norms_equals_global_norm, hη]
    exact g_measure_lower_bound_explicit le_rfl (by linarith)
  · rw [total, sum_of_norms_equals_global_norm, hη]
    exact g_measure_upper_bound_explicit (by linarith) (by linarith)
  · rw [total]
    refine (meet_norm_sum_upper_bound_separated_set_cardinality_bounds S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end separated_set_cardinality_bounds

theorem main_result_hypothesis_b : hypothesis_b_is_existence_of_solution := by
  intro ι _ _ dep S _
  show ∃ t, S.span_relation_weighted_sum_generators t (5 * (13 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := separated_set_cardinality_bounds.exists_near_optimal_element S rfl
  rw [box_set_digit_bounds.ghost_box_membership_iff (box_set_digit_bounds.digit_weight_ge_one S)] at ht
  have back : S.weighted_product_of_powers * (S.P.r / S.weighted_product_of_powers) = S.P.r := mul_div_cancel₀ _ S.weighted_product_of_powers_positive.ne'
  have bound : S.weighted_product_of_powers * (5 * ((13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) * (S.P.r / S.weighted_product_of_powers)) =
      5 * (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.weighted_product_of_powers_positive, back]
    exact mul_le_mul_of_nonneg_left mass S.weighted_product_of_powers_positive.le
  · exact (mul_le_mul_of_nonneg_left ker S.weighted_product_of_powers_positive.le).trans_eq bound

section pairing_with_nu_definition
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem constant_nonnegativity {S : full_setup_structure dep} {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ} (h : S.span_relation_weighted_sum_generators t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem lift_measure_bounds (S : full_setup_structure dep) {Z : S.Ω.Sub Unit} (h : S.X.computable_with_exp_bound S.P ≤ Z) :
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

theorem width_decomposition (S : full_setup_structure dep) : S.X.relative_measure_of_cell_submodule S.P = log_cubed_bound (S.X.M S.P) - log_cubed_bound (S.X.computable_with_exp_bound S.P) := by
  rw [main_structure_unitary_approximation_setup.relative_measure_of_cell_submodule, valued_lattice.rel, inf_eq_right.2 S.x_bound_le_m]
  rfl
end pairing_with_nu_definition

theorem counting_sandwich_implies_uniform_error : implication_counting_sandwich_to_uniform_error := by
  intro theorem_statement ι _ _ dep C₀ S _ t ht
  have count := theorem_statement dep
  have hC : 0 ≤ combined_param (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by unfold combined_param base_exp_two_b_pow_b; positivity
  show |Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) * log_cubed_bound (S.stab_sup_pi t) - S.X.relative_measure_of_cell_submodule S.P| ≤
    2 * (combined_param (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) + (1 + combined_param (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))) * |C₀| +
      10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P
  generalize combined_param (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := constant_nonnegativity ht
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

theorem volume_approx_implies_lattice_index_error : implication_approximation_to_lattice_index_error := by
  intro theorem_statement ι _ _ dep C₀ S _ t ht
  have count := theorem_statement dep
  have hC : 0 ≤ scaled_exp_8b (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by unfold scaled_exp_8b base_exp_two_b_pow_b; positivity
  show log_cubed_bound (⊤ : S.m.N.Sub Unit) - log_cubed_bound (((S.stab_sup_pi t).pow _).sub_matrix_map S.evaluated_function ⊔ S.m.lift (S.X.computable_with_exp_bound S.P) : S.m.N.Sub Unit) ≤
    (2 * (scaled_exp_8b (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) + 2 * |C₀| + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) + 2) *
      S.P.ε * S.X.relative_measure_of_cell_submodule S.P
  generalize scaled_exp_8b (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := constant_nonnegativity ht
  have image := rank_volume_bound.main_rank_inequality S t ht.high
  have top := (lift_measure_bounds S (le_top (a := S.X.computable_with_exp_bound S.P))).2
  have witt_index_pair_witt_vector_ghost_component_ball_bounds := (lift_measure_bounds S le_rfl).1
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
  linarith [width_decomposition S]

theorem implication_chain_to_main_density : implication_chain_to_main_1 := by
  intro tot h_tot ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ bound_expr_2 (count_in_set dep) C₀ := by unfold bound_expr_2 scaled_exp_8b base_exp_two_b_pow_b; positivity
  show |log_cubed_bound (S.sub_with_lift t Z) - (log_cubed_bound Z - log_cubed_bound (S.X.computable_with_exp_bound S.P))| ≤ (bound_expr (count_in_set dep) C₀ + bound_expr_2 (count_in_set dep) C₀ + 2) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have distance_p1X_2L := h_tot dep C₀ S hS t ht
  have depends_on_union_smul := rank_volume_bound.rank_difference_formula_rank_volume_bound S.evaluated_function ((S.stab_sup_pi t).pow _) (S.m.lift Z)
  have below := val_strictMono_x.monotone (sup_le_sup_left (S.m.mono hO) (((S.stab_sup_pi t).pow _).sub_matrix_map S.evaluated_function))
  have above := val_strictMono_x.monotone (le_top (a := ((S.stab_sup_pi t).pow _).sub_matrix_map S.evaluated_function ⊔ S.m.lift Z))
  obtain ⟨u₁, sum_problem_instance_parameters⟩ := lift_measure_bounds S (le_top (a := S.X.computable_with_exp_bound S.P))
  obtain ⟨z₁, z₂⟩ := lift_measure_bounds S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ sum_problem_instance_parameters
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [entropy_pow_eq_card_mul] at depends_on_union_smul
  have pos : 0 ≤ bound_expr_2 (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.x_positive_frobenius_weighted_sandwich.le
  rw [full_setup_structure.sub_with_lift, abs_le]
  constructor <;> linarith [width_decomposition S]

end bounded_height_framework.E.pair_correlation_complexity
