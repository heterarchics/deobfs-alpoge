import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem inf_pred_iff {α : Type} (q : α → Prop) (a b : boolean_formula α) : (a ⊓ b).holds_free_lattice_evaluation q ↔ a.holds_free_lattice_evaluation q ∧ b.holds_free_lattice_evaluation q := Iff.rfl

theorem map_norm_bound_local_field_graph_evaluation {α β : Type} (g : α → boolean_formula β) (c : ℕ) (hg : ∀ a, expression_node_count (g a) ≤ c) (x : boolean_formula α) :
    expression_node_count (x.bind_2 g) ≤ c * expression_node_count x := by
  induction x with
  | atom a => simpa [boolean_formula.bind_2, expression_node_count] using hg a
  | sup x y ih ih' =>
    simp only [boolean_formula.bind_2, expression_node_count]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [boolean_formula.bind_2, expression_node_count]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'

theorem expression_node_count_of_sup_list {α : Type} (x₀ : boolean_formula α) : ∀ l : List (boolean_formula α), expression_node_count (boolean_formula.supList x₀ l) = expression_node_count x₀ + (l.map expression_node_count).sum
  | [] => by simp [boolean_formula.supList]
  | a :: l => by
    have ih := expression_node_count_of_sup_list x₀ l
    simp only [boolean_formula.supList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, expression_node_count, ih]
    omega

theorem append_norm_additive {α : Type} (x₀ : boolean_formula α) : ∀ l : List (boolean_formula α), expression_node_count (boolean_formula.infList x₀ l) = expression_node_count x₀ + (l.map expression_node_count).sum
  | [] => by simp [boolean_formula.infList]
  | a :: l => by
    have ih := append_norm_additive x₀ l
    simp only [boolean_formula.infList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, expression_node_count, ih]
    omega

theorem atom_map_sum_length {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => boolean_formula.atom (f b)).map expression_node_count).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, atom_map_sum_length f l, expression_node_count]
    omega

section ultrafilter_limit_structure_reduction_valuation_roth
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : ultrafilter_limit_structure_reduction_valuation_roth) {V : Type} [Zero V]

theorem matroid_M_norm_bound : expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s : boolean_formula (G.step_data_transference_main dep V)) ≤ 2 * max (Fintype.card (G.partition_block dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.partition_block dep))
  rw [Finset.card_univ] at hlen
  unfold G.ultrafilter_limit_structure_reduction_valuation_roth.M
  split
  · simp only [expression_node_count]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [append_norm_additive, List.map_map]
    have h_sum_elim_eq : (expression_node_count ∘ G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s (V := V) : G.partition_block dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [h_sum_elim_eq, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s β : boolean_formula (G.step_data_transference_main dep V)) = 2 := rfl
    rw [h2]
    omega

theorem matroid_norm_eq : expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s : boolean_formula (G.step_data_transference_main dep V)) =
    expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s : boolean_formula (G.step_data_transference_main dep V)) + 1 + Fintype.card (G.partition_block dep) := by
  have h := expression_node_count_of_sup_list (boolean_formula.atom (G.ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps dep s 1 1 : G.step_data_transference_main dep V))
    ((Finset.univ : Finset (G.partition_block dep)).toList.map fun β => boolean_formula.atom (G.ultrafilter_limit_structure_reduction_valuation_roth.atom_2 dep β (s.A + s.ε * s.N)))
  rw [atom_map_sum_length, Finset.length_toList, Finset.card_univ] at h
  show expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s : boolean_formula (G.step_data_transference_main dep V)) + expression_node_count (boolean_formula.supList _ _) = _
  rw [h]
  simp only [expression_node_count]
  omega

theorem matroid_S_norm_eq (a : bounded_height_framework.move_type ι V) : expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.S dep s a) =
    expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s : boolean_formula (G.step_data_transference_main dep V)) + 1 + expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s : boolean_formula (G.step_data_transference_main dep V)) := by
  cases a <;> rfl

theorem matroid_S_norm_bound (a : bounded_height_framework.move_type ι V) :
    expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.S dep s a) ≤ 5 * max (Fintype.card (G.partition_block dep)) 1 + 2 := by
  rw [matroid_S_norm_eq, matroid_norm_eq]
  have h1 := matroid_M_norm_bound dep s (V := V)
  have h2 : Fintype.card (G.partition_block dep) ≤ max (Fintype.card (G.partition_block dep)) 1 := le_max_left _ _
  omega

theorem card_dep_le_k_sq (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.partition_block dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.partition_block dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.partition_block dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc

end ultrafilter_limit_structure_reduction_valuation_roth

theorem weight_growth_bound_instance : weight_growth_bound := by
  intro T s m h b x
  have hk := h.wf.card
  have h_reindex : Fintype.card (G.partition_block T.dep) ≤ m ^ 2 := by
    have h1 := card_dep_le_k_sq T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have exponential_inverse_for_level_two : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : bounded_height_framework.move_type T.ι T.V,
      expression_node_count (G.ultrafilter_limit_structure_reduction_valuation_roth.S (V := valuation_ring_structure T) T.dep s (G.map_3 (fun v => ((v, b) : valuation_ring_structure T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := matroid_S_norm_bound (V := valuation_ring_structure T) T.dep s (G.map_3 (fun v => ((v, b) : valuation_ring_structure T)) a)
    have h4 : max (Fintype.card (G.partition_block T.dep)) 1 ≤ m ^ 2 := max_le h_reindex exponential_inverse_for_level_two
    generalize m ^ 2 = M at *
    omega
  exact map_norm_bound_local_field_graph_evaluation _ _ hS x

theorem rule_rank_bound_instance : rule_rank_bound := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold bounded_height_framework.rule_2.K at hK
  rw [boolean_formula.list_operation_preserves_predicate] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold bounded_height_framework.rule_2.K
    rw [expression_node_count_of_sup_list, List.map_map]
    rfl
  · have hf' := (inf_pred_iff _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((boolean_formula.holds_atom _ _).1 hf'.2).1⟩

end bounded_height_framework.E.local_field_graph_evaluation
