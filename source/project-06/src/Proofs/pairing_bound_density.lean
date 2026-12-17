import Proofs.volume_counting_bound

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

theorem theorem_E_main : implication_chain_to_main_2 := by
  intro h_intro_var_5 h_count_5 count_both_true_false
  intro ι _ _ dep C₀ S hε t h z T θ hT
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
  have len := (abs_le.1 (h_intro_var_5 dep C₀ S hε t h _ (S.lattice_invariant_sandwiched z T θ).1 (S.lattice_invariant_sandwiched z T θ).2)).2
  have extract_node_data := S.sieve_discrepancy_bound z T θ
  have flat := (abs_le.1 (valuation_counting_bounds.measure_real_part_approximation S (fun β => finset_sum_zf (gen_set_at_j dep T) β)
    (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ))).2
  have cut := (valuation_counting_bounds.counting_function_monotone S _ (c := θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (h_count_5 dep S _ θ' hτ)
  have low := valuation_counting_bounds.counting_weight_upper_bound h hτ θ'
  have high := count_both_true_false dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : total_bound (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P = sum_of_bounds (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P +
      20 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P + scaled_exp_8b_alt (count_in_set dep) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P +
      bound_with_abs_C0 (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P + 2 * (2 * |C₀| * S.P.ε * S.X.relative_measure_of_cell_submodule S.P) := by
    simp only [total_bound, count_in_set]; ring
  show _ ≤ total_bound (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P
  rw [split]
  linarith

theorem theorem_E_secondary : condition_a_implies_main_density := by
  intro h_intro_var_5 intro_hyp_2 count_both_true_false
  intro ι _ _ dep C₀ S hε t h ω γ hω sup_icIci_family
  have hτ : valuation_counting_bounds.nnreal_weighted_index fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, sup_icIci_family.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * 1 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨sup_icIci_family.choose⟩)
  show _ ≤ total_bound_2 (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P
  rw [valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.dist_eq_rank_sub (S.sieve_bound_comparison h ω γ), val_unfold, val_unfold, valuation_counting_bounds.volume_finrank_product]
  have len := (abs_le.1 (h_intro_var_5 dep C₀ S hε t h _ (S.lattice_invariant_weighted_sandwich ω γ).1 (S.lattice_invariant_weighted_sandwich ω γ).2)).2
  have extract_node_data := S.sieve_discrepancy_bound_weights ω γ
  have flat := (abs_le.1 (valuation_counting_bounds.measure_real_part_approximation S (fun β => ω β.1.1) (γ - 1))).1
  have rational_linear_map_integrality := (abs_le.1 (intro_hyp_2 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (valuation_counting_bounds.card_le_finrank_plus_weighted_count S ω γ) (valued_complete_lattice.padic_val_nonneg_from_norm_bound (S.stab_sup_pi t))
  have high := count_both_true_false dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [val_unfold] at dim
  have split : total_bound_2 (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P = sum_of_bounds (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P +
      20 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P + bound_expr (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P +
      bound_with_abs_C0 (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
    simp only [total_bound_2, count_in_set]; ring
  rw [split]
  linarith

section section_scope_3
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem finrank_eq_card_basis_2 (S : full_setup_structure dep) :
    Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N) = Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem card_basis_positive (S : full_setup_structure dep) : 0 < Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions] using S.ratio_pos_x⟩⟩
theorem pairing_bounded_by_card (S : full_setup_structure dep) (b b' : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N)) :
    0 ≤ relative_rank_complement b b' ∧ relative_rank_complement b b' ≤ Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) b' : ℝ) ≤ Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrank_eq_card_basis_2 S))
  rw [relative_rank_complement]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) b')]
theorem pairing_approximation_error_pair_correlation_complexity (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)
    (b b' : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) * log_cubed_bound (S.stab_sup_pi t) - S.X.relative_measure_of_cell_submodule S.P| ≤ e) :
    |relative_rank_complement b b' * log_cubed_bound (S.stab_sup_pi t) -
      S.X.relative_measure_of_cell_submodule S.P * (relative_rank_complement b b' / Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) := Nat.cast_pos.2 (card_basis_positive S)
  obtain ⟨low, high⟩ := pairing_bounded_by_card S b b'
  have factor : relative_rank_complement b b' * log_cubed_bound (S.stab_sup_pi t) - S.X.relative_measure_of_cell_submodule S.P * (relative_rank_complement b b' / Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N)) =
      relative_rank_complement b b' / Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) *
        (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) * log_cubed_bound (S.stab_sup_pi t) - S.X.relative_measure_of_cell_submodule S.P) := by
    field_simp
  rw [finrank_eq_card_basis_2 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem monotone_scaled_product (S : full_setup_structure dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P ≤ C' * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  gcongr
  exacts [S.x_positive_frobenius_weighted_sandwich.le, S.ok.ε_pos.le]

theorem main_bound_with_pair (h_z_theta_bound : main_bound_with_z_theta) (h_main_weights : main_bound_with_weights) (dep : ι → ℕ) (C₀ : ℝ) (S : full_setup_structure dep) (hS : S.P.ε ≤ 1)
    (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (ht : S.span_relation_weighted_sum_generators t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.computable_with_exp_bound S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      valued_lattice.join_meet_val_diff (S.sub_with_lift t Z) (S.submodule_from_submodule t b) ≤ max (total_bound (count_in_set dep) C₀) (total_bound_2 (count_in_set dep) C₀) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.lattice_invariant_sandwiched z T θ, (h_z_theta_bound dep C₀ S hS t ht z T θ hT).trans (monotone_scaled_product S (le_max_left _ _))⟩
  · exact ⟨S.lattice_invariant_weighted_sandwich ω γ, (h_main_weights dep C₀ S hS t ht ω γ h₁ h₂).trans (monotone_scaled_product S (le_max_right _ _))⟩
end section_scope_3

theorem instance_pair_correlation_complexity : condition_b_implies_main_bound := by
  intro h_intro_43 h_z_theta_bound h_main_weights h_intro_var_5 intro_hyp_2
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : max_bound_times_six (count_in_set dep) = 6 * max (max (max (total_bound (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))) (total_bound_2 (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))))
      (sum_of_bounds (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep)))) (bound_expr (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))) := rfl
  show _ ≤ max_bound_times_six (count_in_set dep) * (expression_node_count x + expression_node_count y) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P
  rw [hD]
  set C := max (max (max (total_bound (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))) (total_bound_2 (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))))
      (sum_of_bounds (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep)))) (bound_expr (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))) with hC
  obtain ⟨t, ht⟩ := h_intro_43 dep S hS
  have ratio_map : ∀ a, S.Pair (Z a) (b a) → (S.X.computable_with_exp_bound S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      valued_lattice.join_meet_val_diff (S.sub_with_lift t (Z a)) (S.submodule_from_submodule t (b a)) ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := fun a pa =>
    have hp := main_bound_with_pair h_z_theta_bound h_main_weights dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (monotone_scaled_product S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have def_nu_bounds : ∀ Z', S.X.computable_with_exp_bound S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |log_cubed_bound (S.sub_with_lift t Z') - (log_cubed_bound Z' - log_cubed_bound (S.X.computable_with_exp_bound S.P))| ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := fun Z' h₁ h₂ =>
    (h_intro_var_5 dep _ S hS t ht Z' h₁ h₂).trans (monotone_scaled_product S (le_max_of_le_left (le_max_right _ _)))
  have mass := (intro_hyp_2 dep _ S hS t ht).trans (monotone_scaled_product S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P)
  have feasible_set_def := expression_rel_difference_bound (f := S.sub_with_lift t) (b := fun a => S.submodule_from_submodule t (b a)) (fun Z _ => S.meet_distributes_over_map t Z) def_nu_bounds
    (hx.mono fun a => ratio_map a) (hy.mono fun a => ratio_map a)
  have frame_R_finite_rank_and_basis := pairing_approximation_error_pair_correlation_complexity S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := (abs_nonneg _).trans frame_R_finite_rank_and_basis
  have size : (1 : ℝ) ≤ expression_node_count x + expression_node_count y := by exact_mod_cast (node_count_at_least_one x).trans (Nat.le_add_right ..)
  rw [S.rel_eval_formula] at feasible_set_def
  calc _ ≤ _ := abs_sub_le _ (relative_rank_complement (x.eval b) (y.eval b) * log_cubed_bound (S.stab_sup_pi t)) _
    _ ≤ 5 * (expression_node_count x + expression_node_count y) * (C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P) + (expression_node_count x + expression_node_count y) * (C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P) :=
      add_le_add feasible_set_def (frame_R_finite_rank_and_basis.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end bounded_height_framework.E.pair_correlation_complexity
