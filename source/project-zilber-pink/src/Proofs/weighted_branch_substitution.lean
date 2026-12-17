module

public import Proofs.entropy_partition_identity

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀] {D : mesh_data B} (t : data_structure_indexed_norm_entropy_fiber D Z W) (T : compatible_family_truncated_gauge_approximation B Z W V X)
  (T₀ : compatible_family_truncated_gauge_approximation B Z₀ W₀ V X₀) (s : B → Finset Z₀) (H : Finset D.C) (i : D.C)

def C_expression (ι : Z₀) :
    ∀ p, weighted_labeling_data Z₀ W₀ X X₀ t → sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => saturation_set Z₀ W₀ t) p → ℚ :=
  gen_sum_coproduct t (admissible_tree_pullback_submodule (insert i H)) (in_hit_set (insert i H)) fun q z => if classify_query_to_cell D q = some i then ι else z
    (Q_to_B D q)

def scaled_approximating_set : (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => saturation_set Z₀ W₀ t) p) → ℚ :=
  has_transition (fun h : weighted_labeling_data Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => C_expression t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def weighted_function_with_dropped_branch (ι : Z₀) : (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => saturation_set Z₀ W₀ t) p) → ℚ :=
  has_transition (wt t T T₀ (drop s (D.map_c_to_b i) ι)) (C_expression t H i ι)

omit [Fintype V][DecidableEq V][∀ v, Fintype (X v)][∀ v, Fintype (X₀ v)][Fintype Z₀][Fintype W₀] in
theorem weight_drop_decomposition (b : B) (ι : Z₀) (h : weighted_labeling_data Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = lift_equiv (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  simp only [wt, ← mul_assoc, ← truth_value_conjunction_multiplicative]
  congr 2
  refine prop_to_field_indicator_iff ?_
  rw [drop, Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S, mem_erase]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun b' => if e : b' = b then e ▸ h2 else h3 b' e⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1, h2 b⟩, fun b' _ => h2 b'⟩⟩

omit [Fintype B] [DecidableEq B] in
theorem insert_membership_iff {H : Finset D.C} {i : D.C} {q : Q D} :
    admissible_tree_pullback_submodule (insert i H) q ↔ classify_query_to_cell D q = some i ∨ admissible_tree_pullback_submodule H q := by
  rw [admissible_tree_pullback_submodule, admissible_tree_pullback_submodule, hit_set_insert_iff, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem substitution_off_target_agrees (ι : Z₀) {q : Q D} (hq : classify_query_to_cell D q ≠ some i) (h : weighted_labeling_data Z₀ W₀ X X₀ t)
    (x : saturation_set Z₀ W₀ t) :
    C_expression t H i ι (.inr q) h x =
      gen_sum_coproduct t (admissible_tree_pullback_submodule H) (in_hit_set H) (fun q z => z (Q_to_B D q)) (.inr q) h x := by
  simp [C_expression, gen_sum_coproduct, insert_membership_iff, hit_set_insert_iff, hq]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem substitution_on_target_expansion (ι : Z₀) {q : Q D} (hq : classify_query_to_cell D q = some i) (h : weighted_labeling_data Z₀ W₀ X X₀ t)
    (x : saturation_set Z₀ W₀ t) :
    C_expression t H i ι (.inr q) h x = lift_equiv (q.isLeft → x.1.2 = h.1.2.2 (Q_to_B D q)) * lift_equiv (x.1.1 = ι) *
      (post t q (extract_state t q (h.2 ι)) x.2.2 *
        lift_equiv (∀ ι', ι' ≠ ι → x.2.1 ι' = extract_state t q (h.2 ι'))) := by
  simp [C_expression, gen_sum_coproduct, gen, curry_at_pair, conditional_true_case t (hit_set_insert_iff.2 (.inl hq)), hq, insert_membership_iff]

variable {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀)
include hD

theorem partition_sum_decomposition_weighted_sum_evaluation : scaled_approximating_set t T T₀ s H i = global_sum t T T₀ s (insert i H) + ∑ ι, weighted_function_with_dropped_branch t T T₀ s H i ι := by
  funext x
  simp only [scaled_approximating_set, global_sum, weighted_function_with_dropped_branch, has_transition, Pi.add_apply, Finset.sum_apply, weight_drop_decomposition,
    Fintype.sum_prod_type (α₁ := weighted_labeling_data Z₀ W₀ X X₀ t)]
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hn : ∏ p, C_expression t H i (h.1.2.1 (D.map_c_to_b i)) p h (x p) =
      ∏ p, gen_sum_coproduct t (admissible_tree_pullback_submodule (insert i H)) (in_hit_set (insert i H)) (fun q z => z (Q_to_B D q)) p h (x p) := by
    refine prod_congr rfl fun p _ => ?_
    rcases p with v | q
    · rfl
    simp only [C_expression, gen_sum_coproduct]
    split_ifs with hq <;> simp [classify_query_determines_value hD, hq]
  rw
    [← hn, ← sum_indicator_eq_single_symm (h.1.2.1 (D.map_c_to_b i)) fun ι => wt t T T₀ s h * ∏ p, C_expression t H i ι p h (x
      p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.map_c_to_b i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem base_function_on_target {q : Q D} (hq : classify_query_to_cell D q = some i) (h : weighted_labeling_data Z₀ W₀ X X₀ t) (x : saturation_set Z₀ W₀ t) :
    gen_sum_coproduct t (admissible_tree_pullback_submodule H) (in_hit_set H) (fun q z => z (Q_to_B D q)) (.inr q) h x =
      lift_equiv (q.isLeft → x.1.2 = h.1.2.2 (Q_to_B D q)) * lift_equiv (x.2.1 = fun ι => extract_state t q (h.2 ι)) := by
  simp only [gen_sum_coproduct, gen]
  rw [dependent_conditional_false_case t (non_member_exclusion hi hq),
    positive_eq_one fun h' => absurd h' (non_member_excludes_from_cover hD hi hq), mul_one]

theorem nonnegativity_of_total_sum [Nonempty Z₀] :
    approximation_data_structure_inner_product_convergence (scaled_approximating_set t T T₀ s H i)
      (proj_second_component (global_sum t T T₀ s H) (x_implies_M Z₀ (finset_of_predicate_weighted_sum_evaluation V fun q => classify_query_to_cell D q = some i))) := by
  rw [scaled_approximating_set, global_sum, x_implies_M, mul_product_weighted_sum_evaluation]
  refine loc_invariant_under_equiv (Equiv.refl _) (fun _ => (mul_one _).symm) fun p => ?_
  rcases p with v | q
  · exact Loc.of_composition_weighted_sum_evaluation_3 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by simp [C_expression, gen_sum_coproduct]
  by_cases hq : classify_query_to_cell D q = some i
  · refine Loc.height_sum_le_bounded_arithmetic_instances_3 (fun y (k : auto_prop t) => post t q k y.2.2)
      (fun y k => ((y.1, Function.update y.2.1 y.1.1 k, y.2.2), y.1.1)) fun h _ y => ?_
    simp only [Equiv.refl_apply, substitution_on_target_expansion t H i _ hq, base_function_on_target t hD hi hq, inr_mem_finset_iff, hq,
      true_implies, indicator_function_update_eq]
    by_cases hy : y.1.1 = h.2
    · rw [Fintype.sum_eq_single (extract_state t q (h.1.2 y.1.1))]
      · simp [hy]
        ring
      · intro k hk
        simp [negative_eq_zero hk]
    · simp [negative_eq_zero hy]
  · exact Loc.of_composition_weighted_sum_evaluation_3 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by
      simp [substitution_off_target_agrees t H i h.2 hq, hq]

theorem fiber_sum_nonnegativity (ι : Z₀) : approximation_data_structure_inner_product_convergence (proj_second_component (weighted_function_with_dropped_branch t T T₀ s H i ι) (indicator_map t V ∅))
    (proj_second_component (indicator_map t V {i}) (global_sum t T T₀ (drop s (D.map_c_to_b i) ι) H)) := by
  rw [weighted_function_with_dropped_branch, indicator_map, indicator_map, global_sum, mul_product_weighted_sum_evaluation, mul_product_weighted_sum_evaluation]
  refine loc_invariant_under_equiv (split_rearrange_equiv t fun _ => only (D.map_c_to_b i) ι) (fun h => ?_) fun p => ?_
  · simp only [split_rearrange_equiv, Equiv.coe_fn_mk, mul_one, one_mul, weight_drop_decomposition]
    by_cases hz : h.1.1.2.1 (D.map_c_to_b i) = ι
    · simp [hz]
    have hl : ∀ b, only (D.map_c_to_b i) ι b ≠ some (h.1.1.2.1 b) := fun b => by
      unfold only; split_ifs with hb
      exacts [fun e => hz (by subst hb; exact (Option.some.inj e).symm), nofun]
    simp [wt, swap_linear_equiv, hl]
  rcases p with v | q
  · exact Loc.of_composition_weighted_sum_evaluation_3 (fun x => (x.2, x.1)) fun h _ x => by simp [C_expression, gen_sum_coproduct, sum_elim_eval, split_rearrange_equiv]
  by_cases hn : Q_to_B D q = D.map_c_to_b i
  · have hc : only (D.map_c_to_b i) ι (Q_to_B D q) = some ι := by simp [only, hn]
    refine Loc.subst (fun x => lift_equiv (classify_query_to_cell D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), (x.1.1, Function.update   x.1.2.1 ι x.2.1, x.1.2.2)))
      fun h hS x => ?_
    by_cases hq : classify_query_to_cell D q = some i
    · simp [substitution_on_target_expansion t H i ι hq, sum_elim_eval, split_rearrange_equiv, hq, base_function_on_target    t hD hi hq, eval_split_sum_case, hc,
        eval_split_snd_update_some t _ _ q hc, indicator_update_eq_factorization_weighted_sum_evaluation_3, conditional_false_case                     t (empty_set_hits_no_query q),
        conditional_true_case t (hit_set_singleton_iff.2 hq)]
      ring
    have kernel_nonzero : h.1.1.2.1 (Q_to_B D q) ≠ ι := by
      rw [hn]; exact indicator_ne_zero_implies_weighted_sum_evaluation_3 (left_ne_zero_of_mul (by            rwa [mul_one, weight_drop_decomposition] at hS))
    have key := indicator_gen_update_weight t (in_hit_set H q) q kernel_nonzero (fun ι' =>     extract_state t q (h.1.2 ι')) x.1.2.1 x.2.1
      (extract_state t q h.2) x.1.2.2
    beta_reduce at key
    simp [substitution_off_target_agrees t H i ι hq, sum_elim_eval, split_rearrange_equiv, gen_sum_coproduct, gen,    hq, eval_split_sum_case, hc,
      eval_split_snd_update_some t _ _ q hc, conditional_false_case t (empty_set_hits_no_query                     q), conditional_false_case t
        (hq ∘ hit_set_singleton_iff.1)]
    linear_combination (-(lift_equiv (q.isLeft → x.1.1.2 = h.1.1.2.2 (Q_to_B D q)) *
      lift_equiv (admissible_tree_pullback_submodule H q → x.1.1.1 = h.1.1.2.1 (Q_to_B D q)))) * key
  · have hq : classify_query_to_cell D q ≠ some i := fun e => hn (classify_query_determines_value hD e)
    have hc : only (D.map_c_to_b i) ι (Q_to_B D q) = none := by simp [only, hn]
    exact Loc.of_composition_weighted_sum_evaluation_3 (fun x => (x.2, x.1)) fun h _ x => by
      simp [substitution_off_target_agrees t H i ι hq, sum_elim_eval, split_rearrange_equiv, gen_sum_coproduct, eval_split_sum_case, hc,
        eval_split_snd_update_none t _ _ q hc, conditional_false_case t (empty_set_hits_no_query q), conditional_false_case t
          (hq ∘ hit_set_singleton_iff.1)]
      ring

variable (F : Flat) (y : V → grid_pair) {U : ℝ}
  (hU : ∀ s, global_sum t T T₀ s H ≠ 0 → F.val (approx_of_leq_R (global_sum t T T₀ s H) (D.mesh_data_sum_elimination y)) ≤ U)
include hU

theorem log_bound_total_sum [Nonempty Z₀] (h0 : scaled_approximating_set t T T₀ s H i ≠ 0) :
    F.val (approx_of_leq_R (scaled_approximating_set t T T₀ s H i) (D.mesh_data_sum_elimination y)) ≤
      U + mean_width (D.pos '' {a | D.mesh_data_map a = some i}) * Real.log (Fintype.card Z₀) := by
  have hr := nonnegativity_of_total_sum t T T₀ s hD hi
  have hn : global_sum t T T₀ s H ≠ 0 := fun e => hr.equiv_nonzero_T h0 (by rw [e]; funext; simp [proj_second_component])
  refine (F.lift_zmod_equidistribution_approximation hr _).trans ((F.matrix_mul_span_mem _ _ _).trans (add_le_add (hU s hn) ?_))
  rw [flat_val_of_indicator_partition, image_composition_eq]
  exact mul_le_mul_of_nonneg_right (fiber_measure_bound_by_pos hD i) (Real.log_natCast_nonneg _)

theorem log_bound_fiber_sum (ι : Z₀) (h0 : weighted_function_with_dropped_branch t T T₀ s H i ι ≠ 0) :
    F.val (approx_of_leq_R (weighted_function_with_dropped_branch t T T₀ s H i ι) (D.mesh_data_sum_elimination y)) ≤ U - t.defect_term_definition i := by
  have hr := fiber_sum_nonnegativity t T T₀ s hD hi ι
  have he := base_partition_function_nonzero (V := V) t
  have h1 := (F.lift_zmod_equidistribution_approximation hr (D.mesh_data_sum_elimination y)).trans (F.matrix_mul_span_mem _ _ _)
  rw [F.mul _ _ _ h0 he] at h1
  linarith [flat_val_bound_by_sum_minus_term t hD F y i, flat_val_upper_bound_empty t F y,
    hU _ fun e => hr.equiv_nonzero_T (mul_ne_zero_2 h0 he) (by rw [e]; funext; simp [proj_second_component])]

theorem log_bound_extended_sum [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.eval_subst_valuation (D.mesh_data_sum_elimination y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.defect_term_definition i) (h0 : global_sum t T T₀ s (insert i H) ≠ 0) :
    F.val (approx_of_leq_R (global_sum t T T₀ s (insert i H)) (D.mesh_data_sum_elimination y)) ≤
      U + mean_width (D.pos '' {a | D.mesh_data_map a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have h_g_dominates : F.g (D.mesh_data_sum_elimination y) ≤ G := (F.g_le_flat_convexity_interpolation _).trans hG
  have h2 := Real.log_nonneg one_le_two
  have hL := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hV := mul_nonneg (nonneg_indexed_norm_entropy_fiber_3 (Set.toFinite (D.pos '' {a | D.mesh_data_map a = some i})).isBounded) hL
  have term_vzvylp := mul_nonneg ((F.g_is_nonneg _).trans h_g_dominates) h2
  have hI := log_bound_total_sum t T T₀ s hD hi F y hU
  have hR : ∑ ι, weighted_function_with_dropped_branch t T T₀ s H i ι ≠ 0 →
      F.val (approx_of_leq_R (-∑ ι, weighted_function_with_dropped_branch t T T₀ s H i ι) (D.mesh_data_sum_elimination y)) ≤ U := fun hw => by
    rw [← neg_one_smul ℚ, F.smul (by norm_num)]
    refine (F.sum_beta_bound _ _ (log_bound_fiber_sum t T T₀ s hD hi F y hU) hw).trans ?_
    linarith [mul_le_mul_of_nonneg_right h_g_dominates hL]
  rw [← add_neg_cancel_right (global_sum t T T₀ s (insert i H)) (∑ ι, weighted_function_with_dropped_branch t T T₀ s H i ι),
    ← partition_sum_decomposition_weighted_sum_evaluation t T T₀ s H i hD] at h0 ⊢
  by_cases kernel_preservation_bounded_height_polynomials_and_eigenform_existence : scaled_approximating_set t T T₀ s H i = 0
  · rw [kernel_preservation_bounded_height_polynomials_and_eigenform_existence, zero_add] at h0 ⊢
    linarith [hR fun e => h0 (by rw [e, neg_zero])]
  by_cases hw : ∑ ι, weighted_function_with_dropped_branch t T T₀ s H i ι = 0
  · rw [hw, neg_zero, add_zero]
    linarith [hI kernel_preservation_bounded_height_polynomials_and_eigenform_existence]
  exact (F.add _ _ _ kernel_preservation_bounded_height_polynomials_and_eigenform_existence (neg_ne_zero.2 hw) h0).trans (add_le_add (max_le (hI kernel_preservation_bounded_height_polynomials_and_eigenform_existence)
    ((hR hw).trans (by linarith))) ((div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right h_g_dominates h2)))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
