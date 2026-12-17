module

public import Proofs.filtration_weight_bounds
import Proofs.box_set_volume_digit_weight
import Proofs.submodule_relation_props

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem full_setup_structure.step_filter_upper_bound (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) {a : graded_ideal_witt_constructions.spanning_communicator_condition dep}
    (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.exists_le_A_k_R) :
    theta_log_map (S.div_nat_map t) - theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤ theta_log_map (S.div_nat_map (t + a)) := by
  have e := rank_decompose_via_hom (S.h.μ (MvPolynomial.monomial a 1)) (S.div_nat_map t)
  have h₁ := rank_monotone_in_naturals ((S.relation_monomial_mu a).div_nat_map t)
  have h₂ := rank_monotone_in_naturals (inf_le_inf_left (S.div_nat_map t) (S.span_mu_monomial_leq_target h))
  linarith

namespace box_set_digit_bounds
variable (S : full_setup_structure dep)

private theorem norm_difference_bound_on_separated_set {t t' : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ}
    (ht : t ∈ tensor_step_sup (eta_decay_rate S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ tensor_step_sup (eta_decay_rate S) (3 * S.P.Δ) S.P.Δ) :
    theta_log_map (S.div_nat_map t) - theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤ theta_log_map (S.div_nat_map t') := by
  have hq β : (0 : ℝ) < eta_decay_rate S β := one_pos.trans_le (weight_at_least_one_box_set_digit_bounds S β)
  simp only [constrained_sub_membership_iff (weight_at_least_one_box_set_digit_bounds S), div_lt_iff₀ (hq _), le_div_iff₀ (hq _)] at ht ht'
  have hN : 4 * S.P.Δ ≤ S.exists_le_A_k_R := by
    linarith [delta_le_N S, S.delta_at_least_eight, show S.P.N ≤ S.exists_le_A_k_R from Nat.le_ceil _]
  have hle β : t β ≤ t' β := by
    exact_mod_cast (by linarith [(ht β).2, (ht' β).1] : (t β : ℝ) ≤ t' β)
  convert S.step_filter_upper_bound t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => ?_ using 3
  · funext β; simp [Nat.add_sub_cancel' (hle β)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.sub_apply]
  refine (Nat.sub_le _ _).trans ((Nat.cast_le (α := ℝ)).1 ?_)
  push_cast
  nlinarith [(ht' β).2, hq β]

private theorem chain_term_norm_sum_equals_product_norm (a : ℝ) :
    ∑ t ∈ tensor_step_sup (eta_decay_rate S) a S.P.Δ, theta_log_map (S.div_nat_map t) = theta_log_map (S.m.a.G.sub_2 (bounded_lattice_finset S a)) := by
  simpa only [top_inf_eq] using (measure_decomposition_box_set_digit_bounds_3 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem sum_meet_norm_upper_bound : ∑ t ∈ tensor_step_sup (eta_decay_rate S) (2 * S.P.Δ) S.P.Δ, theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤
    5 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  simp only [inf_comm (S.div_nat_map _)]
  rw [← measure_decomposition_box_set_digit_bounds_3 S.target_is_finite_gen]
  refine le_trans (rank_monotone_in_naturals (inf_le_inf_left _ (S.m.a.G.indicator_submodule_mono fun d hd _ => ?_))) S.kernel
  intro β
  linarith [(mem_set_value_bounds hd β).2, delta_le_N S, S.delta_at_least_eight, show S.P.N ≤ S.exists_le_A_k_R from Nat.le_ceil _]

private theorem nat_exp_growth_bound {a : ℝ} (ha : 0 ≤ a) : (tensor_step_sup (eta_decay_rate S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers := by
  refine (box_card_upper_bound (weight_at_least_one_box_set_digit_bounds S) ha (by linarith [S.delta_at_least_eight])).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (perturbed_power_upper_bound (by linarith [S.delta_at_least_eight]) zero_le_one
    S.ok.ε_pos.le (by linarith [S.ok.tower_one_lower_bound])
    (by linarith [product_bound_c_times_three_Q_pow_thirteen S, card_epsilon_nonneg S, S.ok.ε_pos])) S.positive_frobenius_weighted_sandwich.le

private theorem cardinality_lower_bound_separated_set {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers ≤
      (tensor_step_sup (eta_decay_rate S) a S.P.Δ).card := by
  refine le_trans ?_ (box_card_lower_bound (weight_at_least_one_box_set_digit_bounds S) ha (by linarith [S.delta_at_least_eight]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (perturbed_power_lower_bound _ (by linarith [S.delta_at_least_eight]) (by linarith [epsilon_at_most_one_over_hundred S])
    (by linarith [S.ok.tower_one_lower_bound])) S.positive_frobenius_weighted_sandwich.le

private theorem existence_good_point_near_target {η : ℝ}
    (hη : η = (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) :
    ∃ t ∈ tensor_step_sup (eta_decay_rate S) (2 * S.P.Δ) S.P.Δ,
      |theta_log_map (S.div_nat_map t) - S.P.r / S.weighted_product_of_powers| ≤ 5 * η * (S.P.r / S.weighted_product_of_powers) ∧
      theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤ 5 * η * (S.P.r / S.weighted_product_of_powers) := by
  have hΔ : 0 < S.P.Δ := by linarith [S.delta_at_least_eight]
  have hV := mul_pos (pow_pos hΔ (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))) S.positive_frobenius_weighted_sandwich
  have hVr : S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers * (S.P.r / S.weighted_product_of_powers) =
      S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by field_simp [S.positive_frobenius_weighted_sandwich.ne']
  have := product_bound_c_times_three_Q_pow_thirteen S
  have := card_epsilon_nonneg S
  have hε := S.ok.ε_pos
  subst hη
  refine dense_nonempty hV (div_pos S.ok.r_pos S.positive_frobenius_weighted_sandwich) (by positivity) (by linarith) hε
    (by linarith) (fun _ => rank_nonneg_matrix_rank_submodule _) (Finset.card_pos.1 ?_) ((nat_exp_growth_bound S (by linarith)).trans ?_)
    ((cardinality_lower_bound_separated_set S (by linarith)).trans' ?_) ?_ ?_ ?_ fun _ ht _ ht' => norm_difference_bound_on_separated_set S ht ht'
  · exact_mod_cast (mul_pos (mul_pos (by linarith) (pow_pos hΔ _)) S.positive_frobenius_weighted_sandwich).trans_le
      (cardinality_lower_bound_separated_set S (a := 2 * S.P.Δ) (by linarith))
  all_goals try rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hV.le
  all_goals rw [hVr]
  · rw [chain_term_norm_sum_equals_product_norm]; exact generated_set_measure_lower le_rfl (by linarith [delta_le_N S])
  · rw [chain_term_norm_sum_equals_product_norm]; exact generated_set_measure_upper (by linarith) (by linarith [delta_le_N S])
  · exact (sum_meet_norm_upper_bound S).trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (mul_pos S.ok.r_pos (pow_pos hΔ _)).le)
end box_set_digit_bounds

theorem bounded_factorization (dep : ι → ℕ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∃ t, S.field_data t C := by
  refine ⟨5 * (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1), 1, by positivity, one_pos,
    fun S _ => ?_⟩
  obtain ⟨t, ht, hm, hk⟩ := box_set_digit_bounds.existence_good_point_near_target S rfl
  rw [box_set_digit_bounds.constrained_sub_membership_iff (box_set_digit_bounds.weight_at_least_one_box_set_digit_bounds S)] at ht
  have hP := S.positive_frobenius_weighted_sandwich
  rw [← mul_div_assoc, le_div_iff₀ hP] at hm hk
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, by linarith⟩
  rw [show S.weighted_product_of_powers * theta_log_map (S.div_nat_map t) - S.P.r = (theta_log_map (S.div_nat_map t) - S.P.r / S.weighted_product_of_powers) * S.weighted_product_of_powers by
    field_simp [hP.ne'], abs_mul, abs_of_pos hP]
  linarith

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
