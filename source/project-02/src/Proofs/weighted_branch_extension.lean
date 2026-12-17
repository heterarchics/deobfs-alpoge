module

public import Proofs.entropy_partition_decomposition

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : mesh_data B} (t : data_structure_indexed_norm_entropy_fiber D Z W) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (T₀ : good_tuple_structure_truncated_gauge_approximation B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def approximation_depth_bound (ι : Z₀) :
    ∀ p, weighted_labeling_data Z₀ W₀ X X₀ t → sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => product_finite_type Z₀ W₀ t) p → ℚ :=
  pointwise_weight t (adjoin_simple_condition (insert i H)) (in_hit_set (insert i H)) fun q z => if Q_to_Option_C D q = some i then ι else z (Q_to_B D q)

def scaled_approximating_set : (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => product_finite_type Z₀ W₀ t) p) → ℚ :=
  has_transition (fun h : weighted_labeling_data Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => approximation_depth_bound t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def weighted_function_with_dropped_branch (ι : Z₀) : (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => product_finite_type Z₀ W₀ t) p) → ℚ :=
  has_transition (wt t T T₀ (drop s (D.map_c_to_b i) ι)) (approximation_depth_bound t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem drop_weight_scaling (b : B) (ι : Z₀) (h : weighted_labeling_data Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = is_unit_of_is_unit_submodule (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (is_unit_of_is_unit_submodule (_ ≠ ι)), ← card_conj]
  congr 1
  refine prop_to_field_indicator_iff ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem insert_membership_iff {H : Finset D.C} {i : D.C} {q : Q D} :
    adjoin_simple_condition (insert i H) q ↔ Q_to_Option_C D q = some i ∨ adjoin_simple_condition H q := by
  rw [adjoin_simple_condition, adjoin_simple_condition, hit_set_insert_iff, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem extend_agrees_when_not_inserted (ι : Z₀) {q : Q D} (hq : Q_to_Option_C D q ≠ some i) (h : weighted_labeling_data Z₀ W₀ X X₀ t) (x : product_finite_type Z₀ W₀ t) :
    approximation_depth_bound t H i ι (.inr q) h x = pointwise_weight t (adjoin_simple_condition H) (in_hit_set H) (fun q z => z (Q_to_B D q)) (.inr q) h x := by
  simp only [approximation_depth_bound, pointwise_weight, insert_membership_iff, hit_set_insert_iff, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem extend_at_inserted_node (ι : Z₀) {q : Q D} (hq : Q_to_Option_C D q = some i) (h : weighted_labeling_data Z₀ W₀ X X₀ t) (x : product_finite_type Z₀ W₀ t) :
    approximation_depth_bound t H i ι (.inr q) h x = is_unit_of_is_unit_submodule (q.isLeft → x.1.2 = h.1.2.2 (Q_to_B D q)) * is_unit_of_is_unit_submodule (x.1.1 = ι) *
      (post t q (pole_instance t q (h.2 ι)) x.2.2 * is_unit_of_is_unit_submodule (∀ ι', ι' ≠ ι → x.2.1 ι' = pole_instance t q (h.2 ι'))) := by
  simp only [approximation_depth_bound, pointwise_weight, gen, curry_at_pair, insert_membership_iff, hit_set_insert_iff, hq, true_or, ite_true, conditional_eval_true t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀)
include hD

theorem decomposition_of_combined_function : scaled_approximating_set t T T₀ s H i = global_sum t T T₀ s (insert i H) + ∑ ι, weighted_function_with_dropped_branch t T T₀ s H i ι := by
  funext x
  simp only [scaled_approximating_set, global_sum, weighted_function_with_dropped_branch, has_transition, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, drop_weight_scaling]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, pointwise_weight t (adjoin_simple_condition (insert i H)) (in_hit_set (insert i H)) (fun q z => z (Q_to_B D q)) p h (x p) =
      approximation_depth_bound t H i (h.1.2.1 (D.map_c_to_b i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : Q_to_Option_C D q = some i <;> simp only [approximation_depth_bound, pointwise_weight, hq, ite_true, ite_false]
      rw [Q_to_B_eq_of_some hD hq]
  simp only [right]
  rw [← sum_indicator_rev_eq_at (h.1.2.1 (D.map_c_to_b i)) fun ι => wt t T T₀ s h * ∏ p, approximation_depth_bound t H i ι p h (x p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.map_c_to_b i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem base_function_at_inserted_node {q : Q D} (hq : Q_to_Option_C D q = some i) (h : weighted_labeling_data Z₀ W₀ X X₀ t) (x : product_finite_type Z₀ W₀ t) :
    pointwise_weight t (adjoin_simple_condition H) (in_hit_set H) (fun q z => z (Q_to_B D q)) (.inr q) h x =
      is_unit_of_is_unit_submodule (q.isLeft → x.1.2 = h.1.2.2 (Q_to_B D q)) * is_unit_of_is_unit_submodule (x.2.1 = fun ι => pole_instance t q (h.2 ι)) := by
  simp only [pointwise_weight, gen, indexed_eval_false t (not_in_hit_set_when_disjoint hi hq), not_consistent_if_uncovered hD hi hq, IsEmpty.forall_iff,
    prop_to_field_indicator_true, mul_one]

theorem nonempty_bound_on_combined [Nonempty Z₀] :
    approximation_data_structure_inner_product_convergence (scaled_approximating_set t T T₀ s H i) (add_params (global_sum t T T₀ s H) (x_implies_M Z₀ (finset_from_predicate V fun q => Q_to_Option_C D q = some i))) := by
  rw [global_sum, x_implies_M, partition_function_product_rule]
  refine equiv_preserves_partition_function (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.of_composition_weighted_sum_evaluation_2 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [approximation_depth_bound, pointwise_weight]
  by_cases hq : Q_to_Option_C D q = some i
  · refine Loc.growth_bound_finset_sum (fun (x : product_finite_type Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [extend_at_inserted_node t H i _ hq, base_function_at_inserted_node t hD hi hq, Equiv.refl_apply, mem_right_inr_of_predicate, hq,
      forall_true_left, indicator_update_eq]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← sum_indicator_eq_at_weighted_sum_evaluation (pole_instance t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.of_composition_weighted_sum_evaluation_2 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [extend_agrees_when_not_inserted t H i _ hq, hq]

theorem bound_on_dropped_weighted_function (ι : Z₀) : approximation_data_structure_inner_product_convergence (add_params (weighted_function_with_dropped_branch t T T₀ s H i ι) (indicator_map t V ∅))
    (add_params (indicator_map t V {i}) (global_sum t T T₀ (drop s (D.map_c_to_b i) ι) H)) := by
  rw [weighted_function_with_dropped_branch, indicator_map, indicator_map, global_sum, partition_function_product_rule, partition_function_product_rule]
  refine equiv_preserves_partition_function (split_rearrange_equiv t fun _ => only (D.map_c_to_b i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, drop_weight_scaling, drop_weight_scaling]
    by_cases e : h.1.1.2.1 (D.map_c_to_b i) = ι
    · simp [split_rearrange_equiv, e]
    have key : ∀ b, ¬only (D.map_c_to_b i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, split_rearrange_equiv, swap_indices, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.of_composition_weighted_sum_evaluation_2 (fun x => (x.2, x.1)) fun h _ x => by simp [approximation_depth_bound, pointwise_weight, sum_elim_eval, split_rearrange_equiv]
  by_cases hb : Q_to_B D q = D.map_c_to_b i
  · refine Loc.subst (fun x : product_finite_type Z₀ W₀ t × state_pair_type_def t × main_conjunction_structure t => is_unit_of_is_unit_submodule (Q_to_Option_C D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.map_c_to_b i) ι (Q_to_B D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (Q_to_B D q) ≠ ι := by
      rw [mul_one, drop_weight_scaling] at hh
      exact hb ▸ indicator_ne_zero_implies_weighted_sum_evaluation_2 (left_ne_zero_of_mul hh)
    by_cases hq : Q_to_Option_C D q = some i
    · simp only [extend_at_inserted_node t H i _ hq, base_function_at_inserted_node t hD hi hq, sum_elim_eval, Sum.elim_inr, split_rearrange_equiv, Equiv.coe_fn_mk,
        extract_state_restructured, split_eval_update_some t _ _ q hc, hc, conditional_eval_false t (not_in_empty_hit_set q),
        conditional_eval_true t (hit_set_singleton_iff.2 hq), indicator_update_eq_factorization_weighted_sum_evaluation_2, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [extend_agrees_when_not_inserted t H i _ hq, pointwise_weight, gen, sum_elim_eval, Sum.elim_inr, split_rearrange_equiv, Equiv.coe_fn_mk,
        extract_state_restructured, split_eval_update_some t _ _ q hc, hc, conditional_eval_false t (not_in_empty_hit_set q),
        conditional_eval_false t (mt hit_set_singleton_iff.1 hq), hq, IsEmpty.forall_iff, prop_to_field_indicator_true, one_mul, Option.elim_some]
      rw [mul_left_comm, kernel_update_value_swap t _ q hz fun ι => pole_instance t q (h.1.2 ι), mul_assoc]
  · have hq : Q_to_Option_C D q ≠ some i := mt (Q_to_B_eq_of_some hD) hb
    have hc : only (D.map_c_to_b i) ι (Q_to_B D q) = none := ite_eq_right hb
    refine Loc.of_composition_weighted_sum_evaluation_2 (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [extend_agrees_when_not_inserted t H i _ hq, pointwise_weight, sum_elim_eval, Sum.elim_inr, split_rearrange_equiv, Equiv.coe_fn_mk,
      extract_state_restructured, split_eval_none t _ _ q hc, hc, conditional_eval_false t (not_in_empty_hit_set q),
      conditional_eval_false t (mt hit_set_singleton_iff.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → euclidean_plane) {U : ℝ}
  (hU : ∀ s, global_sum t T T₀ s H ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant (global_sum t T T₀ s H) (D.mesh_data_sum_elimination y)) ≤ U)
include hU

theorem logarithmic_bound_on_combined [Nonempty Z₀] (h0 : scaled_approximating_set t T T₀ s H i ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (scaled_approximating_set t T T₀ s H i) (D.mesh_data_sum_elimination y)) ≤
      U + mean_width (D.pos '' {a | D.mesh_data_map a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := nonempty_bound_on_combined t T T₀ s hD hi
  have hN : global_sum t T T₀ s H ≠ 0 := fun h => hres.map_ne_zero_2 h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.residue_map_abbrev hres _).trans ((F.entropy_subadditive ..).trans (add_le_add (hU s hN) ?_))
  rw [flat_val_of_indicator_partition, image_of_predicate_set_eq]
  exact mul_le_mul_of_nonneg_right (weight_fiber_bound_by_positive hD i) (Real.log_natCast_nonneg _)

theorem val_bound_single_index (ι : Z₀) (h0 : weighted_function_with_dropped_branch t T T₀ s H i ι ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (weighted_function_with_dropped_branch t T T₀ s H i ι) (D.mesh_data_sum_elimination y)) ≤ U - t.defect_quantity i := by
  have hres := bound_on_dropped_weighted_function t T T₀ s hD hi ι
  have hN : global_sum t T T₀ (drop s (D.map_c_to_b i) ι) H ≠ 0 := fun h =>
    hres.map_ne_zero_2 (mul_ne_zero_2 h0 (base_partition_function_nonzero t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.residue_map_abbrev hres (D.mesh_data_sum_elimination y)).trans (F.entropy_subadditive ..)
  rw [F.mul _ _ _ h0 (base_partition_function_nonzero t)] at h
  linarith [hU _ hN, flat_val_lower_bound_empty t F y, flat_val_singleton_bound t hD F y i]

theorem val_bound_insert_index [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.eval_subst_valuation (D.mesh_data_sum_elimination y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.defect_quantity i) (h0 : global_sum t T T₀ s (insert i H) ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (global_sum t T T₀ s (insert i H)) (D.mesh_data_sum_elimination y)) ≤
      U + mean_width (D.pos '' {a | D.mesh_data_map a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.mesh_data_sum_elimination y) ≤ G := (F.g_bounded_by_schmidt_subspace_bound _).trans hG
  have nonvanishing_log_representation := Real.log_natCast_nonneg (Fintype.card Z₀)
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos one_lt_two
  have term_rlfrrq : 0 ≤ G * Real.log 2 := mul_nonneg ((F.g_nonneg_cone_color_count _).trans hg) h_log_two_nonneg.le
  have hV : 0 ≤ mean_width (D.pos '' {a | D.mesh_data_map a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (diameter_nonneg_indexed_norm_entropy_fiber (Set.toFinite _).isBounded) nonvanishing_log_representation
  set R := (-1 : ℚ) • ∑ ι, weighted_function_with_dropped_branch t T T₀ s H i ι with hR
  have hsum : global_sum t T T₀ s (insert i H) = scaled_approximating_set t T T₀ s H i + R := by
    rw [decomposition_of_combined_function t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have det_entropy_bound : R ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant R (D.mesh_data_sum_elimination y)) ≤ U := fun h => by
    have := F.norm_sum_le_sup _ (D.mesh_data_sum_elimination y) (val_bound_single_index t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg nonvanishing_log_representation]
  rw [hsum] at h0 ⊢
  by_cases hI : scaled_approximating_set t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [det_entropy_bound h0]
  have log_bound_combined := logarithmic_bound_on_combined t T T₀ s hD hi F y hU hI
  by_cases r_nonneg : R = 0
  · rw [r_nonneg, add_zero]
    linarith
  have hunit : F.val (mk_valuation_data_entropy_decomposition_determinant (constant_on_finset_indicator (A := Bool) univ) (D.mesh_data_sum_elimination y)) ≤ G * Real.log 2 := (div_le_iff₀ h_log_two_nonneg).1 hg
  exact (F.add _ _ _ hI r_nonneg h0).trans (add_le_add (max_le log_bound_combined (by linarith [det_entropy_bound r_nonneg])) hunit)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
