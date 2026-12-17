module

public import Proofs.lattice_val_measure_bounds
import Proofs.box_set_digit_weight
import Proofs.submodule_relation_properties_2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem full_setup_structure.cell_monotone (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) {a : graded_ideal_witt_constructions.grid_index_type dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.ceiling_of_N) :
    log_cubed_bound (S.stab_sup_pi t) - log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap) ≤ log_cubed_bound (S.stab_sup_pi (t + a)) := by
  have rank := entropy_comap_add (S.h.μ (MvPolynomial.monomial a 1)) (S.stab_sup_pi t)
  have image := rank_mono_x ((S.monomial_satisfies_relation a).stab_sup_pi t)
  have kernel := rank_mono_x (inf_le_inf_left (S.stab_sup_pi t) (S.submodule_leq h))
  linarith

namespace box_set_digit_bounds
variable (S : full_setup_structure dep)

private theorem norm_bound_for_two_indices {t t' : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (ht : t ∈ canonical_chain (digit_weight S) (2 * S.P.Δ) S.P.Δ)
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

private theorem chain_term_norm_sum_equals_product_norm (a : ℝ) :
    ∑ t ∈ canonical_chain (digit_weight S) a S.P.Δ, log_cubed_bound (S.stab_sup_pi t) = log_cubed_bound (S.m.a.G.sub_2 (digit_set_box_set_digit_bounds S a)) := by
  simpa only [top_inf_eq] using (measure_decomposition_box_set_digit_bounds_2 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem meet_norm_sum_upper_bound_box_set_digit_bounds : ∑ t ∈ canonical_chain (digit_weight S) (2 * S.P.Δ) S.P.Δ, log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap) ≤
    5 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  simp only [inf_comm _ S.psi_bot_comap]
  rw [← measure_decomposition_box_set_digit_bounds_2 S.mulLeft_eq_supr_implies_isMulIndependent]
  refine le_trans (rank_mono_x (inf_le_inf_left _ (S.m.a.G.fixed_points_monotone ?_))) S.kernel
  intro d hd _ β
  linarith [(digit_set_value_bounds hd β).2, delta_bound_box_set_digit_bounds S, S.delta_at_least_eight, show S.P.N ≤ S.ceiling_of_N from Nat.le_ceil _]

private theorem plus_two_bounded_by_l {a : ℝ} (ha : 0 ≤ a) : (canonical_chain (digit_weight S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers := by
  refine (lattice_box_card_upper_bound (digit_weight_ge_one S) ha (by linarith [S.delta_at_least_eight])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (delta_plus_s_pow_upper_bound (by linarith [S.delta_at_least_eight]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.sigma_tendsto_at_top]) (by linarith [product_bound_c_times_three_Q_pow_thirteen S, card_L_nonneg S, S.ok.ε_pos])) S.weighted_product_of_powers_positive.le

private theorem index_set_cardinality_lower_bound {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.weighted_product_of_powers ≤
      (canonical_chain (digit_weight S) a S.P.Δ).card := by
  refine le_trans ?_ (lattice_box_card_lower_bound (digit_weight_ge_one S) ha (by linarith [S.delta_at_least_eight]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (delta_minus_s_pow_lower_bound _ (by linarith [S.delta_at_least_eight]) (by linarith [epsilon_upper_bound_one_over_hundred S])
    (by linarith [S.ok.sigma_tendsto_at_top])) S.weighted_product_of_powers_positive.le

private theorem existence_of_good_index_box_set_digit_bounds {η : ℝ} (hη : η = (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1) * S.P.ε) :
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
    fun a ha => by linarith [index_set_cardinality_lower_bound S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine dual_main_dichotomy (T₂ := canonical_chain (digit_weight S) (3 * S.P.Δ) S.P.Δ) (m := fun t => log_cubed_bound (S.stab_sup_pi t))
    (k := fun t => log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap)) hV (div_pos S.ok.r_pos S.weighted_product_of_powers_positive) (by linarith) (by linarith) hε
    (by linarith) (fun _ => rank_nonneg_matrix_rank_submodule _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => norm_bound_for_two_indices S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [plus_two_bounded_by_l S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, chain_term_norm_sum_equals_product_norm, hη]
    exact g_measure_lower_bound_explicit le_rfl (by linarith)
  · rw [total, chain_term_norm_sum_equals_product_norm, hη]
    exact g_measure_upper_bound_explicit (by linarith) (by linarith)
  · rw [total]
    refine (meet_norm_sum_upper_bound_box_set_digit_bounds S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end box_set_digit_bounds

theorem gen_from_step_converse (dep : ι → ℕ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∃ t, S.span_relation_weighted_sum_generators t C := by
  refine ⟨5 * (13 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := box_set_digit_bounds.existence_of_good_index_box_set_digit_bounds S rfl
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

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
