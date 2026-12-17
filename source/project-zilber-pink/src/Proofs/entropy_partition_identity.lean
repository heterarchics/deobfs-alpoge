module

public import Proofs.predicate_finset_bounded

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : mesh_data B}
  (t : data_structure_indexed_norm_entropy_fiber D Z W)

theorem entropy_decomposition_formula_weighted_sum_evaluation : ∑ b, t.entropy_weight b = ∑ b, mean_width (D.node_image b) * Real.log (Fintype.card t.good_structure_bundle) +
    ∑ j, D.level_bound j * Real.log (Fintype.card t.data_structure_height_bounds_and_theta_series_approximation) := by
  simp only [data_structure_indexed_norm_entropy_fiber.entropy_weight, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem partition_identity_empty :
    approximation_data_structure_inner_product_convergence (proj_second_component (multivariate_eval (fun _ : B => t.good_structure_bundle) fun b => finset_of_predicate_weighted_sum_evaluation V fun q : Q D => q.isLeft ∧ Q_to_B D q = b)
      (multivariate_eval (fun _ : D.J => t.data_structure_height_bounds_and_theta_series_approximation) fun j =>
        finset_of_predicate_weighted_sum_evaluation V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (indicator_map t V ∅) := by
  rw [multivariate_eval, multivariate_eval, mul_product_weighted_sum_evaluation, indicator_map]
  refine loc_invariant_under_equiv (Equiv.refl _) (fun _ => mul_one 1) fun p => ?_
  rcases p with v | a | j | j
  · exact Loc.of_composition_weighted_sum_evaluation_3 (fun _ => Classical.arbitrary (auto_prop t × main_conjunction_structure t)) fun h _ y => by
      simp [is_isometric_embedding, sum_elim_eval]
  · exact Loc.extract_state (extract_state t _) (fun k => (k, Classical.arbitrary (main_conjunction_structure t)))
      (fun y k => lift_equiv (y.1 (D.node a) = k.1)) (fun h _ k => conditional_false_case t (empty_set_hits_no_query _) _ _ _ _)
      fun h _ y => by simp [is_isometric_embedding, extract_state, Q_to_B]
  all_goals
    exact Loc.extract_state (extract_state t _) (fun k => (k, Classical.arbitrary (main_conjunction_structure t)))
      (fun y k => lift_equiv (y.2 j = k.2)) (fun h _ k => conditional_false_case t (empty_set_hits_no_query _) _ _ _ _)
      fun h _ y => by simp [is_isometric_embedding, extract_state, Q_to_B]

theorem base_partition_function_nonzero : indicator_map t V ∅ ≠ 0 :=
  (partition_identity_empty t).equiv_nonzero_T (mul_ne_zero_2 (nonzero_weighted_sum_evaluation_4 _ _) (nonzero_weighted_sum_evaluation_4 _ _))

theorem flat_val_upper_bound_empty (F : Flat) (y : V → grid_pair) :
    ∑ b, t.entropy_weight b ≤ F.val (approx_of_leq_R (indicator_map t V ∅) (D.mesh_data_sum_elimination y)) := by
  refine Eq.trans_le ?_ (F.lift_zmod_equidistribution_approximation (partition_identity_empty t) _)
  rw [F.mul _ _ _ (nonzero_weighted_sum_evaluation_4 _ _) (nonzero_weighted_sum_evaluation_4 _ _), flat_val_formula, flat_val_formula, entropy_decomposition_formula_weighted_sum_evaluation]
  simp only [image_composition_eq, left_fiber_eq, right_fiber_measure_eq]

def good_matrix_predicate (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.index_map_3 j ∈ H
  | q => ¬in_hit_set H q

def weighted_contribution (H : Finset D.C) : V ⊕ Q D → holomorphic_function t × main_conjunction_structure t → auto_prop t × main_conjunction_structure t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => build_triple t (in_hit_set H (.inl a)) (.inl a) (extract_state t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    lift_equiv (x.2 j = h.2 j) * if D.index_map_3 j ∈ H then 1 else lift_equiv (x.1 = extract_state t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => lift_equiv (x.1 = extract_state t (.inr (.inr j)) h.1) *
    if D.index_map_3 j ∈ H then t.η j (h.1.1 (D.edge_node j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem inr_inl_membership_iff {H : Finset D.C} {j : D.J} : in_hit_set H (.inr (.inl j)) ↔ D.index_map_3 j ∈ H := by
  simp [in_hit_set, classify_query_to_cell]

omit [Fintype B] [DecidableEq B] in
theorem inr_inr_not_in_H {H : Finset D.C} {j : D.J} : ¬in_hit_set H (.inr (.inr j)) := by
  simp [in_hit_set, classify_query_to_cell]

omit [DecidableEq V] in
theorem as_weighted_count (H : Finset D.C) : indicator_map t V H = has_transition (fun _ => 1) (weighted_contribution t H) := by
  funext x
  simp only [indicator_map, has_transition, Fintype.sum_prod_type, one_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_eq_single fun j => (x (.inr (.inr (.inl j)))).2 j]
  · simp only [Fintype.prod_sum_type, ← prod_mul_distrib]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (prod_congr rfl fun j _ => ?_))
    dsimp only [sum_elim_eval, weighted_contribution, Sum.elim_inr]
    by_cases hj : D.index_map_3 j ∈ H
    · rw [conditional_true_case t (inr_inl_membership_iff.2 hj), conditional_false_case t inr_inr_not_in_H, if_pos hj, if_pos hj]
      simp [post, extract_state, mul_comm]
    · rw [conditional_false_case t (mt inr_inl_membership_iff.1 hj), conditional_false_case t inr_inr_not_in_H, if_neg hj, if_neg hj]
      simp
  · intro o ho
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j))))
      (mul_eq_zero_of_left (negative_eq_zero (Ne.symm hj)) _)

theorem partition_identity_general (H : Finset D.C) :
    approximation_data_structure_inner_product_convergence (indicator_map t V H) (proj_second_component (proj_second_component (multivariate_eval (fun _ : B => t.good_structure_bundle) fun b =>
                                                           finset_of_predicate_weighted_sum_evaluation V fun q : Q D => good_matrix_predicate H q ∧ Q_to_B D q = b)
      (multivariate_eval (fun _ : D.J => t.data_structure_height_bounds_and_theta_series_approximation) fun j => finset_of_predicate_weighted_sum_evaluation V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.index_map_3 j ∉ H ∧ q = .inr (.inl j))))
      (multivariate_eval t.Dc fun j =>
        finset_of_predicate_weighted_sum_evaluation V fun q : Q D => q = .inr (.inl j) ∨ (D.index_map_3 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [as_weighted_count, multivariate_eval, multivariate_eval, multivariate_eval, mul_product_weighted_sum_evaluation, mul_product_weighted_sum_evaluation]
  refine loc_invariant_under_equiv (Equiv.refl _) (fun _ => by simp) fun p => Loc.of_equivalence_relation
    (product_equivalence (product_equivalence (agree_on_indexed_sets_is_equivalence _ p) (agree_on_indexed_sets_is_equivalence _ p))
      (agree_on_indexed_sets_is_equivalence _ p)) id (weighted_contribution t H p) ?_ (fun h _ y => by rw [truth_value_conjunction_multiplicative, truth_value_conjunction_multiplicative] <;> rfl)
    fun _ _ _ => rfl
  rintro a b ⟨⟨h1, h2⟩, h3⟩
  funext x
  rcases p with v | c | j | j
  · rfl
  · by_cases hA : in_hit_set H (.inl c)
    · simp only [weighted_contribution, conditional_true_case t hA]; rfl
    · simp only [weighted_contribution, extract_state, h1 (D.node c) (inr_mem_finset_iff.2 ⟨hA, rfl⟩)]
  · have g_inverse_lipschitz := h3 j (inr_mem_finset_iff.2 (Or.inl rfl))
    by_cases hj : D.index_map_3 j ∈ H
    · simp only [weighted_contribution, if_pos hj, g_inverse_lipschitz]
    · simp only [weighted_contribution, if_neg hj, extract_state, g_inverse_lipschitz,
        h1 (D.edge_node j) (inr_mem_finset_iff.2 ⟨mt inr_inl_membership_iff.1 hj, rfl⟩),
        h2 j (inr_mem_finset_iff.2 (Or.inr ⟨hj, rfl⟩))]
  · have e2 := h2 j (inr_mem_finset_iff.2 (Or.inl rfl))
    by_cases hj : D.index_map_3 j ∈ H
    · simp only [weighted_contribution, if_pos hj, extract_state, e2, h1 (D.edge_node j) (inr_mem_finset_iff.2 ⟨hj, rfl⟩),
        h3 j (inr_mem_finset_iff.2 (Or.inr ⟨hj, rfl⟩))]
    · simp only [weighted_contribution, if_neg hj, extract_state, e2]

theorem flat_val_upper_bound_general (F : Flat) (y : V → grid_pair) (H : Finset D.C) :
    F.val (approx_of_leq_R (indicator_map t V H) (D.mesh_data_sum_elimination y)) ≤
      ∑ b, mean_width (q_d_to_value D '' {q | good_matrix_predicate H q ∧ Q_to_B D q = b}) * Real.log (Fintype.card t.good_structure_bundle) +
        ∑ j, D.level_bound j * Real.log (Fintype.card t.data_structure_height_bounds_and_theta_series_approximation) - ∑ j with D.index_map_3 j ∈ H,
          D.level_bound j * (Real.log (Fintype.card t.data_structure_height_bounds_and_theta_series_approximation) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.lift_zmod_equidistribution_approximation (partition_identity_general t H) _).trans_eq ?_
  rw [F.mul _ _ _ (mul_ne_zero_2 (nonzero_weighted_sum_evaluation_4 _ _) (nonzero_weighted_sum_evaluation_4 _ _)) (nonzero_weighted_sum_evaluation_4 _ _),
    F.mul _ _ _ (nonzero_weighted_sum_evaluation_4 _ _) (nonzero_weighted_sum_evaluation_4 _ _), flat_val_formula, flat_val_formula, flat_val_formula, sum_filter,
    add_assoc, add_sub_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [image_composition_eq]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : D.index_map_3 j ∈ H <;>
    simp only [hj, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or,
      or_comm, singleton_image_measure_zero, right_fiber_measure_eq, ↓reduceIte] <;> ring

variable {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀)
include hD

theorem flat_val_bound_empty_case (F : Flat) (y : V → grid_pair) :
    F.val (approx_of_leq_R (indicator_map t V ∅) (D.mesh_data_sum_elimination y)) ≤ ∑ b, t.entropy_weight b := by
  refine (flat_val_upper_bound_general t F y ∅).trans ?_
  simp only [entropy_decomposition_formula_weighted_sum_evaluation, notMem_empty, filter_false, sum_empty, sub_zero, add_le_add_iff_right]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (constant_fiber_measure_bound hD fun q h => h.2)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))

omit [Fintype B] in
theorem singleton_image_bound (i : D.C) :
    mean_width (q_d_to_value D '' {q | good_matrix_predicate {i} q ∧ Q_to_B D q = D.map_c_to_b i}) ≤
      mean_width (D.node_image (D.map_c_to_b i)) - D.cell_weight i := by
  have hR : (D.def_complement_element i).Finite := (Set.toFinite _).union (Set.toFinite _)
  refine (mono_indexed_norm_entropy_fiber_3 ?_ hR.isBounded).trans (hD.rem i)
  rintro _ ⟨a | j | j, ⟨hk, hn⟩, rfl⟩
  · exact Or.inl ⟨a, ⟨hn, fun h => hk ⟨i, mem_singleton_self i, h⟩⟩, rfl⟩
  · exact Or.inl ⟨D.a1_2 j,
      ⟨hn, fun h => hk ⟨i, mem_singleton_self i, (hD.mesh_consistency j).symm.trans h⟩⟩, rfl⟩
  · exact Or.inr ⟨j, mem_singleton.1 hk, rfl⟩

theorem flat_val_bound_by_sum_minus_term (F : Flat) (y : V → grid_pair) (i : D.C) :
    F.val (approx_of_leq_R (indicator_map t V {i}) (D.mesh_data_sum_elimination y)) ≤ ∑ b, t.entropy_weight b - t.defect_term_definition i := by
  have hL : 0 ≤ Real.log (Fintype.card t.good_structure_bundle) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine (flat_val_upper_bound_general t F y {i}).trans ?_
  rw [entropy_decomposition_formula_weighted_sum_evaluation, data_structure_indexed_norm_entropy_fiber.defect_term_definition, ← add_sum_erase _ _ (mem_univ (D.map_c_to_b i)),
    ← add_sum_erase _ _ (mem_univ (D.map_c_to_b i))]
  simp only [mem_singleton]
  linarith [mul_le_mul_of_nonneg_right (singleton_image_bound hD i) hL,
    sum_le_sum fun b (_ : b ∈ univ.erase (D.map_c_to_b i)) => mul_le_mul_of_nonneg_right
      (constant_fiber_measure_bound hD (r := fun q => good_matrix_predicate {i} q ∧ Q_to_B D q = b) fun q h => h.2) hL]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
