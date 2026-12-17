module

public import Proofs.predicate_finset_bornology

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : mesh_data B}
  (t : data_structure_indexed_norm_entropy_fiber D Z W)

theorem entropy_decomposition_formula_weighted_sum_evaluation : ∑ b, t.entropy_weight b = ∑ b, mean_width (D.node_image b) * Real.log (Fintype.card t.sum_type_with_bool_pair) +
    ∑ j, D.edge_length j * Real.log (Fintype.card t.hensel_lift_main) := by
  simp only [data_structure_indexed_norm_entropy_fiber.entropy_weight, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem base_entropy_decomposition :
    approximation_data_structure_inner_product_convergence (add_params (multivariate_eval (fun _ : B => t.sum_type_with_bool_pair) fun b => finset_from_predicate V fun q : Q D => q.isLeft ∧ Q_to_B D q = b)
      (multivariate_eval (fun _ : D.J => t.hensel_lift_main) fun j => finset_from_predicate V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (indicator_map t V ∅) := by
  rw [multivariate_eval, multivariate_eval, partition_function_product_rule]
  refine equiv_preserves_partition_function (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.of_composition_weighted_sum_evaluation_2 (fun _ => Classical.arbitrary _) fun h _ x => by simp [sum_elim_eval, is_isometric_embedding]
  have hf : ∀ (h : gl_index_type t) (k : state_pair_type_def t), sum_elim_eval t V ∅ (.inr q) h (k, Classical.arbitrary _) = is_unit_of_is_unit_submodule (k = pole_instance t q h) :=
    fun h k => conditional_eval_false t (not_in_empty_hit_set q) ..
  rcases q with a | j | j
  · exact Loc.pole_instance (pole_instance t (.inl a)) _ (fun x k => is_unit_of_is_unit_submodule (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [pole_instance, Q_to_B, is_isometric_embedding]
  · exact Loc.pole_instance (pole_instance t (.inr (.inl j))) _ (fun x k => is_unit_of_is_unit_submodule (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [pole_instance, is_isometric_embedding]
  · exact Loc.pole_instance (pole_instance t (.inr (.inr j))) _ (fun x k => is_unit_of_is_unit_submodule (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [pole_instance, is_isometric_embedding]

theorem base_partition_function_nonzero : indicator_map t V ∅ ≠ 0 :=
  (base_entropy_decomposition t).map_ne_zero_2 (mul_ne_zero_2 (indexed_partition_function_nonzero _ _) (indexed_partition_function_nonzero _ _))

theorem flat_val_lower_bound_empty (F : Flat) (y : V → euclidean_plane) :
    ∑ b, t.entropy_weight b ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (indicator_map t V ∅) (D.mesh_data_sum_elimination y)) := by
  have h := F.residue_map_abbrev (base_entropy_decomposition t) (D.mesh_data_sum_elimination y)
  rw [F.mul _ _ _ (indexed_partition_function_nonzero _ _) (indexed_partition_function_nonzero _ _), flat_val_entropy_decomposition, flat_val_entropy_decomposition] at h
  simpa only [image_of_predicate_set_eq, fiber_eq_image_left, weight_of_inl_inr_pair, entropy_decomposition_formula_weighted_sum_evaluation] using h

def is_fixed_by_group_element (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.index_map_4 j ∈ H
  | q => ¬in_hit_set H q

def weighted_contribution (H : Finset D.C) : V ⊕ Q D → gl_index_type t × main_conjunction_structure t → state_pair_type_def t × main_conjunction_structure t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => build_triple t (in_hit_set H (.inl a)) (.inl a) (pole_instance t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    is_unit_of_is_unit_submodule (x.2 j = h.2 j) * if D.index_map_4 j ∈ H then 1 else is_unit_of_is_unit_submodule (x.1 = pole_instance t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => is_unit_of_is_unit_submodule (x.1 = pole_instance t (.inr (.inr j)) h.1) *
    if D.index_map_4 j ∈ H then t.η j (h.1.1 (D.edge_node j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem left_inr_membership_iff {H : Finset D.C} {j : D.J} : in_hit_set H (.inr (.inl j)) ↔ D.index_map_4 j ∈ H := by simp [in_hit_set, Q_to_Option_C]

omit [Fintype B] [DecidableEq B] in
theorem right_inr_not_member {H : Finset D.C} {j : D.J} : ¬in_hit_set H (.inr (.inr j)) := by simp [in_hit_set, Q_to_Option_C]

omit [DecidableEq V] in
theorem partition_function_as_sum (H : Finset D.C) : indicator_map t V H = has_transition (fun _ => 1) (weighted_contribution t H) := by
  funext x
  simp only [indicator_map, has_transition, one_mul, Fintype.sum_prod_type (α₁ := gl_index_type t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, sum_elim_eval, weighted_contribution, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [conditional_eval_false t right_inr_not_member]
    by_cases hj : D.index_map_4 j ∈ H
    · simp [conditional_eval_true t (left_inr_membership_iff.2 hj), hj, post, pole_instance, mul_comm]
    · simp [conditional_eval_false t (mt left_inr_membership_iff.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [weighted_contribution, indicator_of_false hj.symm])

theorem entropy_partition_identity_weighted_sum_evaluation (H : Finset D.C) :
    approximation_data_structure_inner_product_convergence (indicator_map t V H) (add_params (add_params (multivariate_eval (fun _ : B => t.sum_type_with_bool_pair) fun b => finset_from_predicate V fun q : Q D => is_fixed_by_group_element H q ∧ Q_to_B D q = b)
      (multivariate_eval (fun _ : D.J => t.hensel_lift_main) fun j => finset_from_predicate V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.index_map_4 j ∉ H ∧ q = .inr (.inl j))))
      (multivariate_eval t.Dc fun j => finset_from_predicate V fun q : Q D => q = .inr (.inl j) ∨ (D.index_map_4 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [partition_function_as_sum, multivariate_eval, multivariate_eval, multivariate_eval, partition_function_product_rule, partition_function_product_rule]
  refine equiv_preserves_partition_function (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.loc_via_equivalence_relation (product_equivalence_relation (product_equivalence_relation (indexed_agreement_is_equivalence _ p) (indexed_agreement_is_equivalence _ p))
    (indexed_agreement_is_equivalence _ p)) id (weighted_contribution t H p) ?_ (fun h _ y => by rw [card_conj, card_conj]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : in_hit_set H (.inl a)
    · simp [weighted_contribution, conditional_eval_true t ha, post]
    · simp [weighted_contribution, pole_instance, hl (D.node a) (mem_right_inr_of_predicate.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.index_map_4 j ∈ H
    · simp [weighted_contribution, hj, hcj]
    · simp [weighted_contribution, pole_instance, hj, hcj, hm j (by simp [hj]), hl (D.edge_node j) (mem_right_inr_of_predicate.2 ⟨mt left_inr_membership_iff.1 hj, rfl⟩)]
  · have h_m_le_j := hm j (by simp)
    by_cases hj : D.index_map_4 j ∈ H
    · simp [weighted_contribution, pole_instance, hj, h_m_le_j, hc j (by simp [hj]), hl (D.edge_node j) (mem_right_inr_of_predicate.2 ⟨hj, rfl⟩)]
    · simp [weighted_contribution, pole_instance, hj, h_m_le_j]

theorem flat_val_upper_bound_weighted_sum_evaluation (F : Flat) (y : V → euclidean_plane) (H : Finset D.C) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (indicator_map t V H) (D.mesh_data_sum_elimination y)) ≤
      ∑ b, mean_width (eliminate_to_nat D '' {q | is_fixed_by_group_element H q ∧ Q_to_B D q = b}) * Real.log (Fintype.card t.sum_type_with_bool_pair) +
        ∑ j, D.edge_length j * Real.log (Fintype.card t.hensel_lift_main) - ∑ j with D.index_map_4 j ∈ H,
          D.edge_length j * (Real.log (Fintype.card t.hensel_lift_main) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.residue_map_abbrev (entropy_partition_identity_weighted_sum_evaluation t H) _).trans ?_
  rw [F.mul _ _ _ (mul_ne_zero_2 (indexed_partition_function_nonzero _ _) (indexed_partition_function_nonzero _ _)) (indexed_partition_function_nonzero _ _),
    F.mul _ _ _ (indexed_partition_function_nonzero _ _) (indexed_partition_function_nonzero _ _), flat_val_entropy_decomposition, flat_val_entropy_decomposition, flat_val_entropy_decomposition, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [image_of_predicate_set_eq]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.index_map_4 j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, weight_singleton_zero, weight_of_inl_inr_pair, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, weight_singleton_zero, or_comm (a := _ = Sum.inr (Sum.inr j)),
      weight_of_inl_inr_pair, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀)
include hD

theorem flat_val_empty_upper_bound (F : Flat) (y : V → euclidean_plane) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (indicator_map t V ∅) (D.mesh_data_sum_elimination y)) ≤ ∑ b, t.entropy_weight b := by
  refine (flat_val_upper_bound_weighted_sum_evaluation t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, entropy_decomposition_formula_weighted_sum_evaluation]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (weight_predicate_set_bound_by_fiber hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem singleton_weight_bound (i : D.C) :
    mean_width (eliminate_to_nat D '' {q | is_fixed_by_group_element {i} q ∧ Q_to_B D q = D.map_c_to_b i}) ≤ mean_width (D.node_image (D.map_c_to_b i)) - D.cell_weight i := by
  refine le_trans (diameter_monotone ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (hit_set_singleton_iff.2 h)⟩, rfl⟩
  · exact .inl ⟨D.a1_2 j, ⟨hq.2, fun h => hq.1 (hit_set_singleton_iff.2 ((hD.mesh_consistency j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem flat_val_singleton_bound (F : Flat) (y : V → euclidean_plane) (i : D.C) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (indicator_map t V {i}) (D.mesh_data_sum_elimination y)) ≤ ∑ b, t.entropy_weight b - t.defect_quantity i := by
  refine (flat_val_upper_bound_weighted_sum_evaluation t F y {i}).trans ?_
  have h : ∑ b, mean_width (eliminate_to_nat D '' {q | is_fixed_by_group_element {i} q ∧ Q_to_B D q = b}) ≤ ∑ b, mean_width (D.node_image b) - D.cell_weight i := by
    rw [← add_sum_erase _ _ (mem_univ (D.map_c_to_b i)), ← add_sum_erase _ _ (mem_univ (D.map_c_to_b i))]
    have := sum_le_sum (s := univ.erase (D.map_c_to_b i)) fun b _ =>
      weight_predicate_set_bound_by_fiber (r := fun q => is_fixed_by_group_element {i} q ∧ Q_to_B D q = b) hD fun _ h => h.2
    linarith [singleton_weight_bound hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.sum_type_with_bool_pair))
  simp only [mem_singleton, entropy_decomposition_formula_weighted_sum_evaluation, data_structure_indexed_norm_entropy_fiber.defect_quantity, ← sum_mul]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
