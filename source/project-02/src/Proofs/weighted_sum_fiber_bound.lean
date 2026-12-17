module

public import Proofs.weighted_sum_evaluation
public import Proofs.flat_value_linear_constraints

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : mesh_data B} (t : data_structure_indexed_norm_entropy_fiber D Z W) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (T₀ : good_tuple_structure_truncated_gauge_approximation B Z₀ W₀ V X₀)

def int_valuation : (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => product_finite_type Z₀ W₀ t) p) → ℚ :=
  has_transition (wt t T T₀ fun _ => univ) (pointwise_weight t (fun _ => True) (in_hit_set univ) fun q z => z (Q_to_B D q))

def sum_type_reassoc : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × gl_index_type t) × (Z₀ → gl_index_type t) ≃
    weighted_labeling_data Z₀ W₀ X X₀ t × gl_index_type t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem product_identity_via_node :
    approximation_data_structure_inner_product_convergence (add_params (add_params (indicator_embed T₀ fun _ => True) (base_tag_true t T)) (indexed_mul (X := fun (_ : Z₀) _ => state_pair_type_def t × main_conjunction_structure t) fun _ => indicator_map t V ∅))
      (add_params (indicator_map t V ∅) (int_valuation t T T₀)) := by
  simp only [indicator_embed, base_tag_true, indicator_map, int_valuation, partition_function_dependent_product, partition_function_product_rule]
  refine equiv_preserves_partition_function ((sum_type_reassoc t).trans (split_rearrange_equiv t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, split_rearrange_equiv, swap_indices, sum_type_reassoc]
  rintro (v | q)
  · refine Loc.of_composition_weighted_sum_evaluation_2 (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [weighted_sum_inl_inr, weighted_sum_with_t, sum_elim_eval, pointwise_weight, split_rearrange_equiv, sum_type_reassoc, card_conj, mul_comm]
  refine Loc.of_composition_weighted_sum_evaluation_2 (fun x : ((Z₀ × W₀) × state_pair_type_def t × main_conjunction_structure t) × (Z₀ → state_pair_type_def t × main_conjunction_structure t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [weighted_sum_inl_inr, weighted_sum_with_t, sum_elim_eval, pointwise_weight, gen, curry_at_pair, Sum.elim_inr, Equiv.trans_apply, split_rearrange_equiv, sum_type_reassoc,
    Equiv.coe_fn_mk, extract_state_restructured, Option.elim_some, conditional_eval_false t (not_in_empty_hit_set q), prod_ite_eq_ite_all, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (Q_to_B D q)
  · have hk := split_eval_update_some t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have cubic_diophantine_bound_for_helper_fn : is_unit_of_is_unit_submodule (∀ ι, (x.2 ι).1 = pole_instance t q (h.2 ι)) =
        is_unit_of_is_unit_submodule ((x.2 x.1.1.1).1 = pole_instance t q (h.2 x.1.1.1)) *
          is_unit_of_is_unit_submodule (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = pole_instance t q (h.2 ι)) := by
      rw [← card_conj]
      refine prop_to_field_indicator_iff ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, cubic_diophantine_bound_for_helper_fn]
    rw [indicator_update_agree_off_diag_weighted_sum_evaluation_2 t (fun ι => (x.2 ι).1) fun ι => pole_instance t q (h.2 ι)]
    ring
  · simp [indicator_of_false e]

def sum_type_selector {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, sum_type_family Y (fun _ : Q D => product_finite_type Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem weight_function_fiber_decomposition (z₀ : B → Z₀) : int_valuation t T T₀ = has_transition (wt t T T₀ fun _ => univ) fun p h x =>
    pointwise_weight t (adjoin_simple_condition univ) (in_hit_set univ) (fun q z => z (Q_to_B D q)) p h x *
      is_unit_of_is_unit_submodule (∀ b, p ∈ finset_from_predicate V (fun q => Q_to_B D q = b) → sum_type_selector t (z₀ b) p x = h.1.2.1 b) := by
  rw [int_valuation]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [pointwise_weight]
  · by_cases e : x.1.1 = h.1.2.1 (Q_to_B D q) <;> simp [pointwise_weight, gen, sum_type_selector, e]

omit [Fintype B] [DecidableEq B] in
theorem left_injection_membership {a : D.A} (ha : D.master_structure a) : adjoin_simple_condition univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (F : Flat) (y : V → euclidean_plane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem fiber_nonempty_weighted_sum_evaluation_2 (b : B) : (finset_from_predicate V fun q : Q D => adjoin_simple_condition univ q ∧ Q_to_B D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.lifted_weighted_sum b).1
  ⟨.inr (.inl a), mem_right_inr_of_predicate.2 ⟨left_injection_membership h, ha⟩⟩

theorem cardinality_difference_bound_weighted_sum_evaluation (b : B) : mean_width (eliminate_to_nat D '' {q | Q_to_B D q = b}) - mean_width (eliminate_to_nat D '' {q | adjoin_simple_condition univ q ∧ Q_to_B D q = b}) ≤ ε := by
  have h : mean_width (D.pos '' {a | D.node a = b ∧ D.master_structure a}) ≤ mean_width (eliminate_to_nat D '' {q | adjoin_simple_condition univ q ∧ Q_to_B D q = b}) := by
    refine diameter_monotone ?_ (image_of_predicate_set_bounded _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨left_injection_membership ha.2, ha.1⟩, rfl⟩
  linarith [(hD.lifted_weighted_sum b).2, weight_predicate_set_bound_by_fiber (r := fun q => Q_to_B D q = b) hD fun _ h => h]

theorem nonvanishing_and_val_bound (z₀ : B → Z₀) (h0 : int_valuation t T T₀ ≠ 0) : global_sum t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (mk_valuation_data_entropy_decomposition_determinant (int_valuation t T T₀) (D.mesh_data_sum_elimination y)) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (global_sum t T T₀ (fun _ => univ) univ) (D.mesh_data_sum_elimination y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (finset_from_predicate V fun q : Q D => adjoin_simple_condition univ q ∧ Q_to_B D q = b) ⊆ finset_from_predicate V fun q => Q_to_B D q = b :=
    fun b => subset_of_predicate_implication fun _ h => h.2
  have chi_exists : ∀ b, ∀ u ∈ finset_from_predicate V fun q : Q D => adjoin_simple_condition univ q ∧ Q_to_B D q = b, ∀ (h : weighted_labeling_data Z₀ W₀ X X₀ t) x,
      pointwise_weight t (adjoin_simple_condition univ) (in_hit_set univ) (fun q z => z (Q_to_B D q)) u h x ≠ 0 → sum_type_selector t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_finset v)
    · obtain ⟨hq, rfl⟩ := mem_right_inr_of_predicate.1 hu
      exact indicator_ne_zero_implies_weighted_sum_evaluation_2 (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := flat_val_bound_with_linear_constraints F (D.mesh_data_sum_elimination y) (wt t T T₀ fun _ => univ) (fun b => sum_type_selector t (z₀ b)) (fun b h => h.1.2.1 b)
    (fiber_nonempty_weighted_sum_evaluation_2 hD) hsub chi_exists
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => cardinality_difference_bound_weighted_sum_evaluation hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← weight_function_fiber_decomposition t T T₀ z₀, ← global_sum] at v1
  simp only [image_of_predicate_set_eq] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨nonzero_constrained_implies_nonzero (fiber_nonempty_weighted_sum_evaluation_2 hD) hsub chi_exists (weight_function_fiber_decomposition t T T₀ z₀ ▸ h0), by linarith⟩

theorem nonvanishing_and_val_bound_refined (h0 : T₀ ≠ 0) (hact : t.conditional_sum_over_fiber T ≠ 0) : global_sum t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (mk_valuation_data_entropy_decomposition_determinant (T₀.weighted_sum_marginalize D.node) (Sum.elim y D.pos)) + F.val (mk_valuation_data_entropy_decomposition_determinant (t.conditional_sum_over_fiber T) (D.mesh_data_sum_elimination y)) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (global_sum t T T₀ (fun _ => univ) univ) (D.mesh_data_sum_elimination y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.entropy_weight b := by
  have hc := (push_eq T₀).map_ne_zero_2 (push_nonzero (nonzero_weighted_sum_evaluation_2 T₀ hD.surjective_cover h0) _)
  have ha := (eval_is_weighted_sum_linear_map t T).map_ne_zero_2 hact
  have he := base_partition_function_nonzero (V := V) t
  have hp : indexed_mul (X := fun (_ : Z₀) _ => state_pair_type_def t × main_conjunction_structure t) (fun _ => indicator_map t V ∅) ≠ 0 := tensor_product_nonzero_entropy_decomposition_determinant fun _ => he
  have hres := product_identity_via_node t T T₀
  have term_fmemnl : int_valuation t T T₀ ≠ 0 := fun h => hres.map_ne_zero_2 (mul_ne_zero_2 (mul_ne_zero_2 hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := nonvanishing_and_val_bound t T T₀ hD F y (Function.ne_iff.1 h0).choose term_fmemnl
  refine ⟨hN, ?_⟩
  have v2 := F.residue_map_abbrev hres (D.mesh_data_sum_elimination y)
  rw [F.mul _ _ _ (mul_ne_zero_2 hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he term_fmemnl, F.indexed_mul _ fun _ => he,
    le_antisymm (flat_val_empty_upper_bound t hD F y) (flat_val_lower_bound_empty t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.residue_map_abbrev (push_eq T₀) (D.mesh_data_sum_elimination y)
  rw [F.push', show D.mesh_data_sum_elimination y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.residue_map_abbrev (eval_is_weighted_sum_linear_map t T) (D.mesh_data_sum_elimination y)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
