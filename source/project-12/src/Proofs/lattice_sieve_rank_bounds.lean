module

public import Proofs.measure_lift_approximation
import Proofs.weighted_volume_counting

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace full_setup_structure
variable (S : full_setup_structure dep)
theorem lattice_invariant_sandwiched (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.computable_with_exp_bound S.P ≤ S.sub_from_integer_weights z T θ ∧ S.sub_from_integer_weights z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.x_bound_le_m⟩
theorem lattice_invariant_weighted_sandwich (ω : ι → ℝ≥0) (γ : ℝ) : S.X.computable_with_exp_bound S.P ≤ S.sub_from_real_weights ω γ ∧ S.sub_from_real_weights ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.x_bound_le_m⟩
theorem submodule_rank_bound_frobenius_weighted_sandwich {t C₀} (h : S.span_relation_weighted_sum_generators t C₀) (φ : graded_ideal_witt_constructions.computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup S.p) dep) {Z : S.Ω.Sub Unit} (morphism_evaluation_at_points : S.X.computable_with_exp_bound S.P ≤ Z)
    (hφ : (S.stab_sup_pi t).map_algEndo (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.stab_sup_pi t).Sub_scaled (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.sub_with_lift t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have T_r_determine_point : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.ad_action_injective_on_basis]
    exact S.h.bas.sum_equivFun _
  have tail_span : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ valuation_counting_bounds.valuation_submodule_valuation_counting_bounds_2 S t (S.m.lift (S.X.computable_with_exp_bound S.P)) := by
    refine valuation_counting_bounds.hilbert_series_le_valuation_submodule h ((S.h.dist.ker _ S.N_leq_prime).le ?_)
    rw [LinearMap.mem_ker, map_sub, T_r_determine_point, sub_self]
  have in_submodule : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ valuation_counting_bounds.valuation_submodule_valuation_counting_bounds_2 S t (S.m.lift Z) := le_trans tail_span (S.m.mono morphism_evaluation_at_points)
  exact valuation_counting_bounds.valuation_of_monomial_combination_valuation_counting_bounds_2 (((valuation_counting_bounds.valuation_submodule_valuation_counting_bounds_2 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 in_submodule)
private theorem submodule_image_rank_bound {t C₀} (h : S.span_relation_weighted_sum_generators t C₀) {U : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup S.p) dep)}
    {Z : S.Ω.Sub Unit} (morphism_evaluation_at_points : S.X.computable_with_exp_bound S.P ≤ Z) (hU : U ≤ valuation_counting_bounds.valuation_submodule_valuation_counting_bounds_2 S t (S.m.lift Z)) :
    S.submodule_from_submodule t (U.map (S.h.π S.P.N)) ≤ S.sub_with_lift t Z := by
  refine smul_submodule_le_iff_unitary_approximation_setup_2.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.submodule_rank_bound_frobenius_weighted_sandwich h φ morphism_evaluation_at_points (hU hφ)
theorem shifted_submodule_rank_bound {t C₀} (h : S.span_relation_weighted_sum_generators t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.submodule_from_submodule t (S.submodule_from_integer_weights_linear z T (θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)) ≤ S.sub_with_lift t (S.sub_from_integer_weights z T θ) := by
  rw [submodule_from_integer_weights_linear, ← S.h.dist.lifting_bound _ S.N_leq_prime]
  exact S.submodule_image_rank_bound h (S.lattice_invariant_sandwiched z T θ).1 (valuation_counting_bounds.map_mul_left_le_valuation_submodule h z T θ)
theorem sieve_bound_comparison {t C₀} (h : S.span_relation_weighted_sum_generators t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.submodule_from_submodule t (S.submodule_from_real_weights_linear ω γ) ≤ S.sub_with_lift t (S.sub_from_real_weights ω γ) := by
  rw [submodule_from_real_weights_linear, ← S.h.dist.tail_span _ S.N_leq_prime _ fun l => (ω l).coe_nonneg]
  exact S.submodule_image_rank_bound h (S.lattice_invariant_weighted_sandwich ω γ).1 (valuation_counting_bounds.hilbert_series_le_valuation_submodule_omega h ω γ)
theorem sieve_discrepancy_bound (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : log_cubed_bound (S.sub_from_integer_weights z T θ) - log_cubed_bound (S.X.computable_with_exp_bound S.P) ≤ (product_gaussian_measure (alg_hom_rename dep) S.κ).real
    (S.P.second_component_in_G (valuation_subring_closure_valuation_geometric_conditions (fun β => finset_sum_zf (gen_set_at_j dep T) β) (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) S.P.N)) :=
  valuation_counting_bounds.measure_difference_upper_bound_valuation_counting_bounds_2 S.X S.P (by linarith [S.delta_at_least_eight]) _ _ θ
theorem sieve_discrepancy_bound_weights (ω : ι → ℝ≥0) (γ : ℝ) : log_cubed_bound (S.sub_from_real_weights ω γ) - log_cubed_bound (S.X.computable_with_exp_bound S.P) ≤
    S.X.relative_measure_of_cell_submodule S.P - (product_gaussian_measure (alg_hom_rename dep) S.κ).real (S.P.second_component_in_G (valuation_subring_closure_valuation_geometric_conditions (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  valuation_counting_bounds.measure_difference_upper_bound_t_gamma S.X S.P _ γ
end full_setup_structure
theorem sieve_majorant_inductive (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.span_relation_weighted_sum_generators t C₀ → ∀ z T θ, (gen_set_at_j dep T).Nonempty →
    valued_lattice.join_meet_val_diff (S.sub_with_lift t (S.sub_from_integer_weights z T θ)) (S.submodule_from_submodule t (S.submodule_from_integer_weights_linear z T θ)) ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, sub_with_lift⟩ := restricted_lift_measure_approximation dep C₀
  obtain ⟨C₂, hC₂, approximating_set⟩ := valuation_counting_bounds.threshold_exists dep
  obtain ⟨C₃, nd_coeff_result, count⟩ := valuation_counting_bounds.weighted_counting_comparison dep C₀
  refine ⟨C₁ + 20 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := valuation_counting_bounds.weighted_count_nonempty_bound_applied hT
  have wide : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * 1 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ with h_theta_2
  have below := S.shifted_submodule_rank_bound h z T θ
  have volume_mono := valuation_counting_bounds.submodule_volume_monotone S t (valuation_counting_bounds.threshold_function_monotone_valuation_counting_bounds S z T (show θ' ≤ θ by linarith))
  have triangular_map := valued_lattice.triangle_inequality_relation (S.sub_with_lift t (S.sub_from_integer_weights z T θ)) (S.submodule_from_submodule t (S.submodule_from_integer_weights_linear z T θ')) (S.submodule_from_submodule t (S.submodule_from_integer_weights_linear z T θ))
  rw [valued_lattice.dist_comm_modular_lattice_metric_2 _ (S.submodule_from_submodule t (S.submodule_from_integer_weights_linear z T θ')), valued_lattice.dist_eq_rank_sub below, valued_lattice.dist_eq_rank_sub volume_mono] at triangular_map
  simp only [val_unfold, valuation_counting_bounds.volume_finrank_product, valuation_counting_bounds.finrank_equals_counting] at triangular_map
  have len := (abs_le.1 (sub_with_lift S hε t h _ (S.lattice_invariant_sandwiched z T θ).1 (S.lattice_invariant_sandwiched z T θ).2)).2
  have extract_node_data := S.sieve_discrepancy_bound z T θ
  have flat := (abs_le.1 (valuation_counting_bounds.measure_real_part_approximation S (fun β => finset_sum_zf (gen_set_at_j dep T) β) (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ))).2
  have cut := (valuation_counting_bounds.counting_function_monotone S _ (c := θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (approximating_set S _ θ' hτ)
  have low := valuation_counting_bounds.counting_weight_upper_bound h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem sieve_majorant_weighted (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.span_relation_weighted_sum_generators t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, 1 / 2 ≤ ω β.1.1) →
    valued_lattice.join_meet_val_diff (S.sub_with_lift t (S.sub_from_real_weights ω γ)) (S.submodule_from_submodule t (S.submodule_from_real_weights_linear ω γ)) ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, sub_with_lift⟩ := restricted_lift_measure_approximation dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := card_sum_le_nq_pow_100 dep C₀
  obtain ⟨C₃, nd_coeff_result, count⟩ := valuation_counting_bounds.weighted_counting_comparison dep C₀
  refine ⟨C₁ + 20 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω sup_icIci_family => ?_⟩
  have hτ : valuation_counting_bounds.nnreal_weighted_index fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, sup_icIci_family.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * 1 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨sup_icIci_family.choose⟩)
  rw [valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.dist_eq_rank_sub (S.sieve_bound_comparison h ω γ), val_unfold, val_unfold, valuation_counting_bounds.volume_finrank_product]
  have len := (abs_le.1 (sub_with_lift S (hε.trans (min_le_left _ _)) t h _ (S.lattice_invariant_weighted_sandwich ω γ).1 (S.lattice_invariant_weighted_sandwich ω γ).2)).2
  have extract_node_data := S.sieve_discrepancy_bound_weights ω γ
  have flat := (abs_le.1 (valuation_counting_bounds.measure_real_part_approximation S (fun β => ω β.1.1) (γ - 1))).1
  have rational_linear_map_integrality := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (valuation_counting_bounds.card_le_finrank_plus_weighted_count S ω γ) (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 (S.stab_sup_pi t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [val_unfold] at dim
  linarith

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
