import Proofs.volume_counting_bound
import Proofs.box_set_volume_digit_weight
import Proofs.submodule_relation_props
import Proofs.matrix_rank_valuation_gap

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

namespace separated_set_cardinality_bounds
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.box_set_digit_bounds
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : full_setup_structure dep)

theorem norm_difference_bound_for_two_indices {t t' : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (ht : t ∈ tensor_step_sup (eta_decay_rate S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ tensor_step_sup (eta_decay_rate S) (3 * S.P.Δ) S.P.Δ) : theta_log_map (S.div_nat_map t) - theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤ theta_log_map (S.div_nat_map t') := by
  rw [constrained_sub_membership_iff (weight_at_least_one_box_set_digit_bounds S)] at ht ht'
  have pos : ∀ β, 0 < eta_decay_rate S β := fun β => one_pos.trans_le (weight_at_least_one_box_set_digit_bounds S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.step_filter_upper_bound t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.exists_le_A_k_R * eta_decay_rate S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, delta_le_N S, S.delta_at_least_eight, show S.P.N ≤ S.exists_le_A_k_R from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.exists_le_A_k_R := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem sum_of_norms_equals_global_norm (a : ℝ) :
    ∑ t ∈ tensor_step_sup (eta_decay_rate S) a S.P.Δ, theta_log_map (S.div_nat_map t) = theta_log_map (S.m.a.G.sub_2 (bounded_lattice_finset S a)) := by
  simpa only [top_inf_eq] using (measure_decomposition_box_set_digit_bounds_3 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem meet_norm_sum_upper_bound_separated_set_cardinality_bounds : ∑ t ∈ tensor_step_sup (eta_decay_rate S) (2 * S.P.Δ) S.P.Δ, theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤
    5 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  simp only [inf_comm _ S.equiv_extension_pointwise_iff]
  rw [← measure_decomposition_box_set_digit_bounds_3 S.target_is_finite_gen]
  refine le_trans (rank_monotone_in_naturals (inf_le_inf_left _ (S.m.a.G.indicator_submodule_mono ?_))) S.kernel
  intro d hd _ β
  linarith [(mem_set_value_bounds hd β).2, delta_le_N S, S.delta_at_least_eight, show S.P.N ≤ S.exists_le_A_k_R from Nat.le_ceil _]

theorem cardinality_upper_bound_separated_set_cardinality_bounds {a : ℝ} (ha : 0 ≤ a) : (tensor_step_sup (eta_decay_rate S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers := by
  refine (box_card_upper_bound (weight_at_least_one_box_set_digit_bounds S) ha (by linarith [S.delta_at_least_eight])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (perturbed_power_upper_bound (by linarith [S.delta_at_least_eight]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.tower_one_lower_bound]) (by linarith [product_bound_c_times_three_Q_pow_thirteen S, card_epsilon_nonneg S, S.ok.ε_pos])) S.positive_frobenius_weighted_sandwich.le

theorem cardinality_lower_bound_separated_set_cardinality_bounds {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers ≤
      (tensor_step_sup (eta_decay_rate S) a S.P.Δ).card := by
  refine le_trans ?_ (box_card_lower_bound (weight_at_least_one_box_set_digit_bounds S) ha (by linarith [S.delta_at_least_eight]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (perturbed_power_lower_bound _ (by linarith [S.delta_at_least_eight]) (by linarith [epsilon_at_most_one_over_hundred S])
    (by linarith [S.ok.tower_one_lower_bound])) S.positive_frobenius_weighted_sandwich.le

theorem exists_near_optimal_element {η : ℝ} (hη : η = (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) :
    ∃ t ∈ tensor_step_sup (eta_decay_rate S) (2 * S.P.Δ) S.P.Δ, |theta_log_map (S.div_nat_map t) - S.P.r / S.weighted_product_of_powers| ≤ 5 * η * (S.P.r / S.weighted_product_of_powers) ∧
      theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤ 5 * η * (S.P.r / S.weighted_product_of_powers) := by
  have hΔ := S.delta_at_least_eight
  have hN := delta_le_N S
  have hb := product_bound_c_times_three_Q_pow_thirteen S
  have hb₀ := card_epsilon_nonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers := mul_pos (pow_pos (by linarith) _) S.positive_frobenius_weighted_sandwich
  have total : S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers * (S.P.r / S.weighted_product_of_powers) =
      S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by field_simp [S.positive_frobenius_weighted_sandwich.ne']
  have up : 1 + 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers) ≤ (tensor_step_sup (eta_decay_rate S) a S.P.Δ).card :=
    fun a ha => by linarith [cardinality_lower_bound_separated_set_cardinality_bounds S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine dense_nonempty (T₂ := tensor_step_sup (eta_decay_rate S) (3 * S.P.Δ) S.P.Δ) (m := fun t => theta_log_map (S.div_nat_map t))
    (k := fun t => theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff)) hV (div_pos S.ok.r_pos S.positive_frobenius_weighted_sandwich) (by linarith) (by linarith) hε
    (by linarith) (fun _ => rank_nonneg_matrix_rank_submodule _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => norm_difference_bound_for_two_indices S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [cardinality_upper_bound_separated_set_cardinality_bounds S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_of_norms_equals_global_norm, hη]
    exact generated_set_measure_lower le_rfl (by linarith)
  · rw [total, sum_of_norms_equals_global_norm, hη]
    exact generated_set_measure_upper (by linarith) (by linarith)
  · rw [total]
    refine (meet_norm_sum_upper_bound_separated_set_cardinality_bounds S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end separated_set_cardinality_bounds

theorem main_result_hypothesis_b : hypothesis_b_is_existence_of_solution := by
  intro ι _ _ dep S _
  show ∃ t, S.field_data t (5 * (13 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := separated_set_cardinality_bounds.exists_near_optimal_element S rfl
  rw [box_set_digit_bounds.constrained_sub_membership_iff (box_set_digit_bounds.weight_at_least_one_box_set_digit_bounds S)] at ht
  have back : S.weighted_product_of_powers * (S.P.r / S.weighted_product_of_powers) = S.P.r := mul_div_cancel₀ _ S.positive_frobenius_weighted_sandwich.ne'
  have bound : S.weighted_product_of_powers * (5 * ((13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) * (S.P.r / S.weighted_product_of_powers)) =
      5 * (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.positive_frobenius_weighted_sandwich, back]
    exact mul_le_mul_of_nonneg_left mass S.positive_frobenius_weighted_sandwich.le
  · exact (mul_le_mul_of_nonneg_left ker S.positive_frobenius_weighted_sandwich.le).trans_eq bound

section pairing_with_nu_definition
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem constant_nonnegativity {S : full_setup_structure dep} {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ} (h : S.field_data t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem lift_measure_bounds (S : full_setup_structure dep) {Z : S.Ω.Sub Unit} (h : S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z) :
    theta_log_map (Z ⊓ S.X.M S.P) - theta_log_map (S.X.kernel_sub S.P) ≤ theta_log_map (S.m.lift Z) ∧
      theta_log_map (S.m.lift Z) ≤ theta_log_map (Z ⊓ S.X.M S.P) - theta_log_map (S.X.kernel_sub S.P) + 2 * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  have lower := S.m.lift_bound_2 Z
  have upper := S.m.log_bound_by_cubic Z
  rw [inf_eq_right.2 (S.leq_frobenius_weighted_sandwich.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) ≤ S.P.ε * (2 * S.X.p_adic_prime_nonzero S.P) :=
    mul_le_mul (by nlinarith [rank_volume_bound.epsilon_bound_at_most_one S]) S.r_delta_pow_card_le_two_x_public
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.delta_at_least_eight]) _)) hε.le
  exact ⟨lower, by linarith⟩

theorem width_decomposition (S : full_setup_structure dep) : S.X.p_adic_prime_nonzero S.P = theta_log_map (S.X.M S.P) - theta_log_map (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) := by
  rw [main_structure_unitary_approximation_setup.p_adic_prime_nonzero, valued_lattice.rel, inf_eq_right.2 S.leq_M]
  rfl
end pairing_with_nu_definition

theorem counting_sandwich_implies_uniform_error : implication_counting_sandwich_to_uniform_error := by
  intro theorem_statement ι _ _ dep C₀ S _ t ht
  have count := theorem_statement dep
  have hC : 0 ≤ combined_param (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by unfold combined_param base_exp_two_b_pow_b; positivity
  show |Fintype.card (separating_model_data S.p dep S.P.N) * theta_log_map (S.div_nat_map t) - S.X.p_adic_prime_nonzero S.P| ≤
    2 * (combined_param (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) + (1 + combined_param (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))) * |C₀| +
      10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * S.P.ε * S.X.p_adic_prime_nonzero S.P
  generalize combined_param (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := constant_nonnegativity ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.x_approximates_r_times_volume
  have radius_volume_bound := rank_volume_bound.volume_times_radius_le_two_x S
  have hε := S.ok.ε_pos
  have hε₁ := rank_volume_bound.epsilon_bound_at_most_one S
  have hr := S.ok.r_pos
  have hm : 0 ≤ theta_log_map (S.div_nat_map t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.card_equals_ncard]
  set V := volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have h_e_eq_zero : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.weighted_product_of_powers * theta_log_map (S.div_nat_map t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.weighted_product_of_powers * theta_log_map (S.div_nat_map t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.weighted_product_of_powers * theta_log_map (S.div_nat_map t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * (S.P.ε * (2 * S.X.p_adic_prime_nonzero S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left radius_volume_bound hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have ring_hom_vanishing_coefficient := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

theorem volume_approx_implies_lattice_index_error : implication_approximation_to_lattice_index_error := by
  intro theorem_statement ι _ _ dep C₀ S _ t ht
  have count := theorem_statement dep
  have hC : 0 ≤ scaled_exp_8b (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by unfold scaled_exp_8b base_exp_two_b_pow_b; positivity
  show theta_log_map (⊤ : S.m.N.Sub Unit) - theta_log_map (((S.div_nat_map t).pow _).sub_map_matrix S.evaluated_function ⊔ S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) : S.m.N.Sub Unit) ≤
    (2 * (scaled_exp_8b (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) + 2 * |C₀| + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) + 2) *
      S.P.ε * S.X.p_adic_prime_nonzero S.P
  generalize scaled_exp_8b (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := constant_nonnegativity ht
  have image := rank_volume_bound.cardinality_weighted_valuation_gap_bound S t ht.high
  have top := (lift_measure_bounds S (le_top (a := S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P))).2
  have witt_poly_var := (lift_measure_bounds S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.leq_M] at witt_poly_var
  have l₂ := (abs_le.1 S.x_approximates_r_times_volume).2
  have radius_volume_bound := rank_volume_bound.volume_times_radius_le_two_x S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have main_conjunction_third_group_holds : 0 ≤ theta_log_map (S.div_nat_map t) - theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) := sub_nonneg.2 (val_strictMono_x.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.weighted_product_of_powers * (theta_log_map (S.div_nat_map t) - theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low main_conjunction_third_group_holds
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) * (S.P.ε * (2 * S.X.p_adic_prime_nonzero S.P)) := by gcongr
  linarith [width_decomposition S]

theorem implication_chain_to_main_density : implication_chain_to_main_1 := by
  intro tot h_tot ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ bound_expr_2 (count_in_set dep) C₀ := by unfold bound_expr_2 scaled_exp_8b base_exp_two_b_pow_b; positivity
  show |theta_log_map (S.sub_with_lift t Z) - (theta_log_map Z - theta_log_map (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P))| ≤ (bound_expr (count_in_set dep) C₀ + bound_expr_2 (count_in_set dep) C₀ + 2) * S.P.ε * S.X.p_adic_prime_nonzero S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have val_power_bound := h_tot dep C₀ S hS t ht
  have H_property := rank_volume_bound.rank_matrix_preimage_join_formula S.evaluated_function ((S.div_nat_map t).pow _) (S.m.lift Z)
  have below := val_strictMono_x.monotone (sup_le_sup_left (S.m.mono hO) (((S.div_nat_map t).pow _).sub_map_matrix S.evaluated_function))
  have above := val_strictMono_x.monotone (le_top (a := ((S.div_nat_map t).pow _).sub_map_matrix S.evaluated_function ⊔ S.m.lift Z))
  obtain ⟨u₁, sum_problem_instance_parameters⟩ := lift_measure_bounds S (le_top (a := S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P))
  obtain ⟨z₁, z₂⟩ := lift_measure_bounds S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ sum_problem_instance_parameters
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [sub_measure_pow_scaling] at H_property
  have pos : 0 ≤ bound_expr_2 (count_in_set dep) C₀ * S.P.ε * S.X.p_adic_prime_nonzero S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.x_of_p_strictly_positive.le
  rw [full_setup_structure.sub_with_lift, abs_le]
  constructor <;> linarith [width_decomposition S]

end bounded_height_framework.E.pair_correlation_complexity
