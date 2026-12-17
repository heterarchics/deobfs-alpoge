module

public import Proofs.rational_weighted_sum
public import Proofs.flat_val_bound_factorization

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : mesh_data B} (t : data_structure_indexed_norm_entropy_fiber D Z W) (T : compatible_family_truncated_gauge_approximation B Z W V X) (T₀ : compatible_family_truncated_gauge_approximation B Z₀ W₀ V X₀)

def int_valuation : (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => saturation_set Z₀ W₀ t) p) → ℚ :=
  has_transition (wt t T T₀ fun _ => univ) (gen_sum_coproduct t (fun _ => True) (in_hit_set univ) fun q z => z (Q_to_B D q))

def butterfly_exchange_law : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × holomorphic_function t) × (Z₀ → holomorphic_function t) ≃
    weighted_labeling_data Z₀ W₀ X X₀ t × holomorphic_function t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem entropy_decomposition_via_opaque_operations :
    approximation_data_structure_inner_product_convergence (proj_second_component (proj_second_component (support_image T₀ fun _ => True) (multiplicative_action_instance t T))
                                                           (indexed_mul (X := fun (_ : Z₀) _ => auto_prop t × main_conjunction_structure t) fun _ => indicator_map t V ∅))
      (proj_second_component (indicator_map t V ∅) (int_valuation t T T₀)) := by
  unfold support_image multiplicative_action_instance indicator_map int_valuation
  rw [pi_product (fun (_ : Z₀) => sum_elim_eval t V ∅)]
  simp only [mul_product_weighted_sum_evaluation]
  refine loc_invariant_under_equiv ((butterfly_exchange_law t).trans (split_rearrange_equiv t
    fun (g : (∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, butterfly_exchange_law, split_rearrange_equiv, swap_linear_equiv]
  rintro (v | q)
  · refine Loc.of_composition_weighted_sum_evaluation_3 (fun y => (Classical.arbitrary _, y.1.2, y.1.1)) fun h _ y => ?_
    simp [rational_weight_def, fiber_action_on_point, sum_elim_eval, gen_sum_coproduct, butterfly_exchange_law, split_rearrange_equiv, truth_value_conjunction_multiplicative, mul_comm]
  refine Loc.of_composition_weighted_sum_evaluation_3 (fun y => (y.2 y.1.1.1, y.1.1,
    Function.update (fun ι => (y.2 ι).1) y.1.1.1 y.1.2.1, y.1.2.2)) fun h _ y => ?_
  obtain ⟨⟨⟨x₀, z, w⟩, a2_2, en⟩, σ⟩ := h
  obtain ⟨⟨⟨ι, w'⟩, k, o⟩, κ⟩ := y
  simp only [rational_weight_def, fiber_action_on_point, sum_elim_eval, gen_sum_coproduct, gen, Sum.elim_inr, Equiv.trans_apply, butterfly_exchange_law, split_rearrange_equiv,
    Equiv.coe_fn_mk, conditional_false_case t (empty_set_hits_no_query q), eval_split_sum_case, Option.elim_some]
  rw [eval_split_snd_update_some t (fun b => some (z b)) (en, σ) q rfl]
  by_cases hι : ι = z (Q_to_B D q)
  · subst hι
    rw [curry_at_pair, indicator_update_agree_off_diag_weighted_sum_evaluation_3, indicator_prod_eq_forall, Function.update_self, Function.update_self]
    have : lift_equiv (∀ i, (κ i).1 = extract_state t q (σ i)) = lift_equiv (_ ∧ _) :=
      prop_to_field_indicator_iff ⟨fun h => ⟨h (z (Q_to_B D q)), fun i (_ : i ≠ _) => h i⟩, fun h i => by
        by_cases hi : i = z (Q_to_B D q); exacts [hi ▸ h.1, h.2 i hi]⟩
    rw [this, truth_value_conjunction_multiplicative]
    ring
  · simp [hι]

def sum_type_selector {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, sum_type_family Y (fun _ : Q D => saturation_set Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem entropy_factorization (z₀ : B → Z₀) : int_valuation t T T₀ = has_transition (wt t T T₀ fun _ => univ) fun p h x =>
    gen_sum_coproduct t (admissible_tree_pullback_submodule univ) (in_hit_set univ) (fun q z => z (Q_to_B D q)) p h x *
      lift_equiv (∀ b, p ∈ finset_of_predicate_weighted_sum_evaluation V (fun q => Q_to_B D q = b) → sum_type_selector t (z₀ b) p x = h.1.2.1 b) := by
  unfold int_valuation
  congr 1
  funext p h x
  rcases p with v | q
  · simp [gen_sum_coproduct]
  · by_cases hq : x.1.1 = h.1.2.1 (Q_to_B D q) <;> simp [gen_sum_coproduct, gen, sum_type_selector, hq]

omit [Fintype B] [DecidableEq B] in
theorem inl_mem_univ {a : D.A} (ha : D.is_active_vertex a) : admissible_tree_pullback_submodule univ (.inl a : Q D) := by
  rcases ha with h | h
  exacts [.inl ⟨_, mem_univ _, (Option.ne_none_iff_exists'.1 h).choose_spec⟩, .inr ⟨rfl, h⟩]

variable {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (F : Flat) (y : V → grid_pair)
include hD

omit [Fintype B] [DecidableEq V] in
theorem fiber_nonempty_weighted_sum_evaluation_3 (b : B) : (finset_of_predicate_weighted_sum_evaluation V fun q : Q D => admissible_tree_pullback_submodule univ q ∧ Q_to_B D q = b).Nonempty := by
  obtain ⟨a, rfl, ha⟩ := (hD.composed_evaluation b).1
  exact ⟨.inr (.inl a), inr_mem_finset_iff.2 ⟨inl_mem_univ ha, rfl⟩⟩

theorem fiber_measure_approximation (b : B) :
    mean_width (q_d_to_value D '' {q | Q_to_B D q = b}) - mean_width (q_d_to_value D '' {q | admissible_tree_pullback_submodule univ q ∧ Q_to_B D q = b}) ≤ ε := by
  have h2 : mean_width (D.pos '' {a | D.node a = b ∧ D.is_active_vertex a}) ≤
      mean_width (q_d_to_value D '' {q | admissible_tree_pullback_submodule univ q ∧ Q_to_B D q = b}) :=
    mono_indexed_norm_entropy_fiber_3 (by rintro _ ⟨a, ⟨rfl, ha⟩, rfl⟩; exact ⟨.inl a, ⟨inl_mem_univ ha, rfl⟩, rfl⟩)
      (image_of_predicate_is_bounded _)
  linarith [(hD.composed_evaluation b).2, constant_fiber_measure_bound hD (r := (Q_to_B D · = b)) fun _ => id]

theorem entropy_subadditivity_bound_weighted_sum_evaluation (z₀ : B → Z₀) (h0 : int_valuation t T T₀ ≠ 0) : global_sum t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (approx_of_leq_R (int_valuation t T T₀) (D.mesh_data_sum_elimination y)) ≤
      F.val (approx_of_leq_R (global_sum t T T₀ (fun _ => univ) univ) (D.mesh_data_sum_elimination y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hS := fiber_nonempty_weighted_sum_evaluation_3 (V := V) hD
  have main_implication_13 : ∀ b, finset_of_predicate_weighted_sum_evaluation V (fun q : Q D => admissible_tree_pullback_submodule univ q ∧ Q_to_B D q = b) ⊆ finset_of_predicate_weighted_sum_evaluation V fun q => Q_to_B D q = b :=
    fun b => finset_of_predicate_monotone fun _ h => h.2
  have hf : ∀ b, ∀ u ∈ finset_of_predicate_weighted_sum_evaluation V (fun q : Q D => admissible_tree_pullback_submodule univ q ∧ Q_to_B D q = b), ∀ (h : weighted_labeling_data Z₀ W₀ X X₀ t) x,
      gen_sum_coproduct t (admissible_tree_pullback_submodule univ) (in_hit_set univ) (fun q z => z (Q_to_B D q)) u h x ≠ 0 →
        sum_type_selector t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_finset_of_predicate v)
    obtain ⟨hq, rfl⟩ := inr_mem_finset_iff.1 hu
    exact indicator_ne_zero_implies_weighted_sum_evaluation_3 (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  rw [entropy_factorization t T T₀ z₀] at h0 ⊢
  have key := flat_val_bound_factorized F (D.mesh_data_sum_elimination y) (wt t T T₀ fun _ => univ) (fun b => sum_type_selector t (z₀ b))
    (fun b (h : weighted_labeling_data Z₀ W₀ X X₀ t) => h.1.2.1 b) hS main_implication_13 hf
  refine ⟨nonvanishing_implies_nonvanishing hS main_implication_13 hf h0, key.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))⟩
  simp only [image_composition_eq]
  simpa using sum_le_card_nsmul univ _ ε fun b _ => fiber_measure_approximation hD b

theorem entropy_combined_bound (h0 : T₀ ≠ 0) (hact : t.marginalize_to_index T ≠ 0) : global_sum t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (approx_of_leq_R (T₀.weighted_sum_marginalize D.node) (Sum.elim y D.pos)) + F.val (approx_of_leq_R (t.marginalize_to_index T) (D.mesh_data_sum_elimination y)) ≤
      F.val (approx_of_leq_R (global_sum t T T₀ (fun _ => univ) univ) (D.mesh_data_sum_elimination y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) +
          (1 - Fintype.card Z₀) * ∑ b, t.entropy_weight b := by
  obtain ⟨z₀, -⟩ := Function.ne_iff.1 h0
  have hc := (push_nonzero (D := D) T₀).equiv_nonzero_T (push_nonzero_2 (node_nonzero T₀ hD.surj_onto_image h0) _)
  have ha := (eval_is_weighted_sum_linear_map t T).equiv_nonzero_T hact
  have he := base_partition_function_nonzero (V := V) t
  have hR := (entropy_decomposition_via_opaque_operations t T T₀).equiv_nonzero_T (mul_ne_zero_2 (mul_ne_zero_2 hc ha) (tensor_product_nonzero_entropy_decomposition_determinant fun _ => he))
  have hf : int_valuation t T T₀ ≠ 0 := fun h => hR (by funext x; simp [proj_second_component, h])
  obtain ⟨hn, boolean_component_weight⟩ := entropy_subadditivity_bound_weighted_sum_evaluation t T T₀ hD F y z₀ hf
  have h1 := F.lift_zmod_equidistribution_approximation (entropy_decomposition_via_opaque_operations t T T₀) (D.mesh_data_sum_elimination y)
  rw [F.mul _ _ _ (mul_ne_zero_2 hc ha) (tensor_product_nonzero_entropy_decomposition_determinant fun _ => he), F.mul _ _ _ hc ha,
    F.indexed_mul _ (fun _ => he),
    F.mul _ _ _ he hf, le_antisymm (flat_val_bound_empty_case t hD F y) (flat_val_upper_bound_empty t F y)] at h1
  have h2 := F.lift_zmod_equidistribution_approximation (push_nonzero (D := D) T₀) (D.mesh_data_sum_elimination y)
  rw [F.push', show D.mesh_data_sum_elimination y ∘ Sum.map id Sum.inl = Sum.elim y D.pos by
    funext p; rcases p with v | a <;> rfl] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  exact ⟨hn, by linarith [F.lift_zmod_equidistribution_approximation (eval_is_weighted_sum_linear_map t T) (D.mesh_data_sum_elimination y)]⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
