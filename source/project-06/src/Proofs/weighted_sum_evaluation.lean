module

public import Proofs.entropy_partition_decomposition

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D : mesh_data B}

def weighted_sum_inl_inr (hz : Q D → Prop) : ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → sum_type_family X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => is_unit_of_is_unit_submodule (x = h.1 v)
  | .inr q, h, x => is_unit_of_is_unit_submodule (q.isLeft → x.2 = h.2.2 (Q_to_B D q)) * is_unit_of_is_unit_submodule (hz q → x.1 = h.2.1 (Q_to_B D q))

def indicator_embed (T₀ : good_tuple_structure_truncated_gauge_approximation B Z₀ W₀ V X₀) (hz : Q D → Prop) : (∀ p, sum_type_family X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  has_transition (fun h => T₀ h.2.1 h.2.2 h.1) (weighted_sum_inl_inr hz)

variable (T₀ : good_tuple_structure_truncated_gauge_approximation B Z₀ W₀ V X₀)

theorem expansion_weighted_sum_evaluation_2 (x : ∀ p, sum_type_family X₀ (fun _ : Q D => Z₀ × W₀) p) : indicator_embed T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, is_unit_of_is_unit_submodule (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [indicator_embed, has_transition, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), weighted_sum_inl_inr, ← card_conj, prod_ite_eq_ite_all, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact prop_to_field_indicator_iff ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (indicator_of_false boolean_component_weight.symm))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem evaluate_via_node_consistency (x : ∀ p, sum_type_family X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.weighted_sum_marginalize D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, is_unit_of_is_unit_submodule (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [good_tuple_structure_truncated_gauge_approximation.weighted_sum_marginalize, is_unit_of_is_unit_submodule, ite_mul, one_mul, zero_mul]

def lift_to_QD {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, sum_type_family Y (fun _ => M) p') → sum_type_family Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.a1_2 D.a1_2) q))

theorem push_eq : approximation_data_structure_inner_product_convergence (push (Sum.map id Sum.inl) (T₀.weighted_sum_marginalize D.node)) (indicator_embed (D := D) T₀ fun _ => True) := by
  refine approximation_data_structure_inner_product_convergence.trans (T := indicator_embed T₀ fun q => q.isLeft)
    (approximation_data_structure_inner_product_convergence.sub' lift_to_QD fun z => by rw [expansion_weighted_sum_evaluation_2, push, evaluate_via_node_consistency]; rfl) ?_
  refine equiv_preserves_partition_function (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.of_composition_weighted_sum_evaluation_2 id fun _ _ _ => rfl
  · exact Loc.of_composition_weighted_sum_evaluation_2 id fun _ _ _ => by simp [weighted_sum_inl_inr]
  · exact Loc.eval_finset_sum_valuation_height_bounds_5 (fun _ _ => 1) (fun (x : Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [weighted_sum_inl_inr] using (sum_indicator_eq_at_weighted_sum_evaluation (h.2.1 (Q_to_B D (.inr j))) fun _ => 1).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem nonzero_weighted_sum_evaluation_2 (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.weighted_sum_marginalize D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [evaluate_via_node_consistency, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (indicator_of_false fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (indicator_of_false fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _

variable (t : data_structure_indexed_norm_entropy_fiber D Z W) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X)

def weighted_sum_with_t : ∀ p, (∀ v, X v) × gl_index_type t → sum_type_family X (fun _ : Q D => state_pair_type_def t × main_conjunction_structure t) p → ℚ
  | .inl v, h, x => is_unit_of_is_unit_submodule (x = h.1 v)
  | .inr q, h, x => build_triple t (in_hit_set univ q) q (extract_state t q h.2) x.1 x.2

def base_tag_true : (∀ p, sum_type_family X (fun _ : Q D => state_pair_type_def t × main_conjunction_structure t) p) → ℚ := has_transition (fun h => tensor_eval t T h.2.1 h.1) (weighted_sum_with_t t)

def lift_to_QD_pair : ∀ p, sum_type_family X t.combined_index_type_entropy_partition_weight p → sum_type_family X (fun _ : Q D => state_pair_type_def t × main_conjunction_structure t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (main_conjunction_structure t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem indicator_eval (a : D.A) (l l' : t.sum_type_with_bool_pair) (m : t.hensel_lift_main) (o : main_conjunction_structure t) :
    build_triple t (in_hit_set univ (.inl a)) (.inl a) (l, m) (l', m) o = is_unit_of_is_unit_submodule (D.mesh_data_map a = none → l' = l) := by
  cases h : D.mesh_data_map a with
  | none => rw [conditional_eval_false t (by simp [in_hit_set, Q_to_Option_C, h])]; simp
  | some i => rw [conditional_eval_true t ⟨i, mem_univ i, h⟩]; simp [post]

theorem eval_composition_law (x : ∀ p, sum_type_family X t.combined_index_type_entropy_partition_weight p) : t.conditional_sum_over_fiber T x = base_tag_true t T fun p => lift_to_QD_pair t p (x p) := by
  rw [base_tag_true, has_transition, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, data_structure_indexed_norm_entropy_fiber.conditional_sum_over_fiber]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, weighted_sum_with_t, lift_to_QD_pair, indicator_eval, conditional_eval_true t (left_inr_membership_iff.2 (mem_univ _)),
        conditional_eval_false t right_inr_not_member, prod_ite_eq_ite_all, post, extract_state, Function.update_self, prod_const_one, prop_to_field_indicator_true, tensor_eval]
      split_ifs with hx
      · rw [indicator_of_true hx]
        ring
      · rw [indicator_of_false hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (conditional_eval_false t right_inr_not_member ..).trans (indicator_of_false fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (indicator_of_false boolean_component_weight.symm))

theorem eval_is_weighted_sum_linear_map : approximation_data_structure_inner_product_convergence (t.conditional_sum_over_fiber T) (base_tag_true t T) := approximation_data_structure_inner_product_convergence.sub' (lift_to_QD_pair t) (eval_composition_law t T)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
