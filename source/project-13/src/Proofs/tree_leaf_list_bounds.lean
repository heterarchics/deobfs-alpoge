import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.opaque_prop_instance
import Proofs.matroid_norm_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_at_least_one)

namespace bounded_coefficient_list_exists

private theorem list_length_le_sum_of_nat_valued {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := list_length_le_sum_of_nat_valued f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private def tree_to_leaf_list {α : Type} : boolean_formula α → List α
  | .atom a => [a]
  | .sup x y => tree_to_leaf_list x ++ tree_to_leaf_list y
  | .inf x y => tree_to_leaf_list x ++ tree_to_leaf_list y

private theorem tree_leaf_list_length_eq_node_count {α : Type} (x : boolean_formula α) : (tree_to_leaf_list x).length = expression_node_count x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [tree_to_leaf_list, expression_node_count, ih, ih']
  | inf x y ih ih' => simp [tree_to_leaf_list, expression_node_count, ih, ih']

private theorem leaf_list_property_implies_tree_property {α : Type} (q : α → Prop) (x : boolean_formula α) :
    (∀ a ∈ tree_to_leaf_list x, q a) → x.holds_free_lattice_evaluation q := by
  induction x with
  | atom a => intro h; exact h a (by simp [tree_to_leaf_list])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [tree_to_leaf_list, ha]),
      ih' fun a ha => h a (by simp [tree_to_leaf_list, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [tree_to_leaf_list, ha]),
      ih' fun a ha => h a (by simp [tree_to_leaf_list, ha])⟩

end bounded_coefficient_list_exists

open bounded_coefficient_list_exists in
theorem condition_c_holds : condition_c_sieve_bilinear_intersection_axioms := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have h_m_ne_zero_2 : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have h_int_approx_bound : T.k ≤ K.Q := h.k.trans h_m_ne_zero_2
  have h_rules_length_le : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => expression_node_count (r.K T.o)).sum :=
          list_length_le_sum_of_nat_valued _ _ fun r _ => node_count_at_least_one _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have feasible_set_cond := (E.ultrafilter_data.opaque_prop_structure_instance.feasible_set_def T s m h).2.1
  set decode_dyadic_level : List T.V := ((E.local_field_graph_evaluation.feasible_set_def T s).flatMap fun x => (tree_to_leaf_list x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with rules_z
  have hlen : decode_dyadic_level.length ≤ K.Q := by
    have h1 : ((E.local_field_graph_evaluation.feasible_set_def T s).flatMap fun x => (tree_to_leaf_list x).map fun i => i.y.1).length ≤
        35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.local_field_graph_evaluation.feasible_set_def T s).map fun x => ((tree_to_leaf_list x).map fun i => i.y.1).length).sum
          = ((E.local_field_graph_evaluation.feasible_set_def T s).map expression_node_count).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, tree_leaf_list_length_eq_node_count]
        _ ≤ 35 * m ^ 3 := feasible_set_cond
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [rules_z, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans h_m_ne_zero_2, fun r hr => ?_,
    decode_dyadic_level, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (bounded_height_framework.G.partition_block T.dep) ≤ Fintype.card T.ι * T.n :=
          E.local_field_graph_evaluation.card_dep_le_k_sq T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact h_rules_length_le.trans h_m_ne_zero_2
  · have h_sum_filter := h.wf.rule r hr
    have hK := h_sum_filter.2.1
    unfold bounded_height_framework.rule_2.K at hK
    rw [boolean_formula.holds_for_cons_iff] at hK
    have hc : (bounded_height_framework.move_type.c r.ω r.γ : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k := ((boolean_formula.holds_atom _ _).1 hK.1).1
    have hS : (bounded_height_framework.move_type.t r.z r.T r.θ : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k := by
      have h1 := h_sum_filter.1
      unfold bounded_height_framework.rule_2.S at h1
      exact (boolean_formula.holds_atom _ _).1 h1
    simp only [bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have pos_log_bound := h_sum_filter.2.2 f hf
    have ht : (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ) : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k :=
      (E.local_field_graph_evaluation.rule_rank_bound_instance T h.wf r hr).2 f hf |>.2
    simp only [bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol] at ht
    have hN : 0 < s.N := s.ratio_pos_x
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_int_approx_bound
      linarith [hS.2.1, ht.2.2]
    refine ⟨pos_log_bound.1, mul_nonneg pos_log_bound.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N pos_log_bound.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine leaf_list_property_implies_tree_property _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
