import Proofs.sieve_main_bounds_2

noncomputable section

namespace multivariate_polynomial_homogeneous.sieve_main_bounds
open entropy_decomposition_determinant bounded_height_framework
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem inf_holds_iff_both_hold {α : Type} (q : α → Prop) (a b : boolean_formula α) :
    (a ⊓ b).holds_free_lattice_evaluation q ↔ a.holds_free_lattice_evaluation q ∧ b.holds_free_lattice_evaluation q :=
  Iff.rfl

private theorem map_norm_bound_sieve_main_bounds {α β : Type} (g : α → boolean_formula β) (c : ℕ) (hg : ∀ a, expression_node_count (g a) ≤ c)
    (x : boolean_formula α) : expression_node_count (x.bind_2 g) ≤ c * expression_node_count x := by
  induction x with
  | atom a => simpa [boolean_formula.bind_2, expression_node_count] using hg a
  | sup x y ih ih' =>
    simp only [boolean_formula.bind_2, expression_node_count, Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [boolean_formula.bind_2, expression_node_count, Nat.mul_add]
    exact Nat.add_le_add ih ih'

private theorem norm_of_fold_add {α : Type} (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    expression_node_count (boolean_formula.supList x₀ l) = expression_node_count x₀ + (l.map expression_node_count).sum := by
  induction l with
  | nil => simp [boolean_formula.supList]
  | cons a l ih =>
    simp only [boolean_formula.supList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, expression_node_count, ih]
    omega

private theorem norm_of_fold_add_right {α : Type} (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    expression_node_count (boolean_formula.infList x₀ l) = expression_node_count x₀ + (l.map expression_node_count).sum := by
  induction l with
  | nil => simp [boolean_formula.infList]
  | cons a l ih =>
    simp only [boolean_formula.infList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, expression_node_count, ih]
    omega

private theorem atom_norm_sum_eq_length {α β : Type} (f : β → α) (l : List β) :
    ((l.map fun b => boolean_formula.atom (f b)).map expression_node_count).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, expression_node_count]
    omega

section scale_params
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : scale_params) {V : Type} [Zero V]

private theorem mat_bound_by_card :
    expression_node_count (G.scale_params.M dep s : boolean_formula (G.step_data_module_map_teichmuller dep V)) ≤ 2 * max (Fintype.card (G.partition_block dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.partition_block dep))
  rw [Finset.card_univ] at hlen
  unfold G.scale_params.M
  split
  · simp only [expression_node_count]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [norm_of_fold_add_right, List.map_map]
    have h_sum_elim_eq : (expression_node_count ∘ G.scale_params.atom_meet dep s (V := V) : G.partition_block dep → ℕ) = fun _ => 2 :=
      funext fun _ => rfl
    rw [h_sum_elim_eq, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : expression_node_count (G.scale_params.atom_meet dep s β : boolean_formula (G.step_data_module_map_teichmuller dep V)) = 2 := rfl
    omega

private theorem norm_relation : expression_node_count (G.scale_params.computable_with_exp_bound dep s : boolean_formula (G.step_data_module_map_teichmuller dep V)) =
    expression_node_count (G.scale_params.M dep s : boolean_formula (G.step_data_module_map_teichmuller dep V)) + 1 + Fintype.card (G.partition_block dep) := by
  have h := norm_of_fold_add (boolean_formula.atom (G.scale_params.step_indicator_diff_orthogonal_pair_lattice_steps dep s 1 1 : G.step_data_module_map_teichmuller dep V))
    ((Finset.univ : Finset (G.partition_block dep)).toList.map
      fun β => boolean_formula.atom (G.scale_params.atom_2 dep β (s.A + s.ε * s.N)))
  rw [atom_norm_sum_eq_length, Finset.length_toList, Finset.card_univ] at h
  change expression_node_count (G.scale_params.M dep s : boolean_formula (G.step_data_module_map_teichmuller dep V)) + expression_node_count (boolean_formula.supList _ _) = _
  rw [h]
  simp only [expression_node_count]
  omega

private theorem norm_S_decomposition (a : bounded_height_framework.move_type ι V) : expression_node_count (G.scale_params.S dep s a) =
    expression_node_count (G.scale_params.M dep s : boolean_formula (G.step_data_module_map_teichmuller dep V)) + 1 + expression_node_count (G.scale_params.computable_with_exp_bound dep s : boolean_formula (G.step_data_module_map_teichmuller dep V)) := by
  cases a <;> rfl

private theorem bound_on_support_card (a : bounded_height_framework.move_type ι V) :
    expression_node_count (G.scale_params.S dep s a) ≤ 5 * max (Fintype.card (G.partition_block dep)) 1 + 2 := by
  have := mat_bound_by_card dep s (V := V)
  have := le_max_left (Fintype.card (G.partition_block dep)) 1
  rw [norm_S_decomposition, norm_relation]
  omega

end scale_params

theorem support_card_le_fintype_mul_n {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (h : ∀ l, dep l ≤ n) : Fintype.card (G.partition_block dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.partition_block dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v => (v.1.1, ⟨v.1.2, v.2.trans_le (h _)⟩)) fun v w hvw => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
      exact Subtype.ext (Prod.ext hvw.1 hvw.2)
  simpa using hc

theorem eval_size_bound_under_sieve : eval_size_bound_sieve_main_bounds := by
  intro T s m h b x
  have hk := h.problem_valid_2.card
  have hm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (hk.2.2.trans_le h.tail_span_le_full_span)
  have h_reindex : Fintype.card (G.partition_block T.dep) ≤ m ^ 2 :=
    (support_card_le_fintype_mul_n T.dep T.n fun l => (h.problem_valid_2.dep l).2).trans <| sq m ▸
      Nat.mul_le_mul (hk.1.trans h.tail_span_le_full_span) (hk.2.1.trans h.tail_span_le_full_span)
  refine map_norm_bound_sieve_main_bounds _ _ (fun a => ?_) x
  have := bound_on_support_card (V := tagged_vertex T) T.dep s (G.map_3 (fun v => ((v, b) : tagged_vertex T)) a)
  have := max_le h_reindex hm
  omega

theorem rule_K_decomposition_main_result : rule_K_decomposition := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold bounded_height_framework.rule_2.K at hK ⊢
  rw [boolean_formula.holds_for_cons_iff] at hK
  refine ⟨by rw [norm_of_fold_add, List.map_map]; rfl, fun f hf => ?_⟩
  have hf' := (inf_holds_iff_both_hold _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
  exact ⟨hf'.1, ((boolean_formula.holds_atom _ _).1 hf'.2).1⟩

end multivariate_polynomial_homogeneous.sieve_main_bounds
