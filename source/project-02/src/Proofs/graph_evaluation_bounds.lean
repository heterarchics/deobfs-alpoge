import Proofs.bounded_rule_computability

namespace bounded_height_framework.E.local_field_graph_evaluation.approximation_transfer_3
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem height_one_condition_monotone {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : bounded_height_framework.move_type ι V), a.valid_encoding_structure_conditional_midpoint_protocol k → a.valid_encoding_structure_conditional_midpoint_protocol k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))

theorem list_element_le_sum_graph_evaluation_list_bounds_3 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (list_element_le_sum_graph_evaluation_list_bounds_3 l x hx).trans (Nat.le_add_left _ _)

theorem weight_at_least_one_graph_evaluation_list_bounds {α : Type} : ∀ (x : boolean_formula α), 1 ≤ expression_node_count x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ expression_node_count x + expression_node_count y
    have := weight_at_least_one_graph_evaluation_list_bounds x
    omega
  | .inf x y => by
    show 1 ≤ expression_node_count x + expression_node_count y
    have := weight_at_least_one_graph_evaluation_list_bounds x
    omega

theorem max_weight_dominates_list_elements {α : Type} (x₀ : boolean_formula α) : ∀ (l : List (boolean_formula α)), ∀ x ∈ l, expression_node_count x ≤ expression_node_count (boolean_formula.supList x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show expression_node_count x ≤ expression_node_count y + expression_node_count (boolean_formula.supList x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (max_weight_dominates_list_elements x₀ l x hx).trans (Nat.le_add_left _ _)

theorem list_length_le_max_weight {α : Type} (x₀ : boolean_formula α) : ∀ (l : List (boolean_formula α)), l.length ≤ expression_node_count (boolean_formula.supList x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ expression_node_count y + expression_node_count (boolean_formula.supList x₀ l)
    have h1 := list_length_le_max_weight x₀ l
    have h2 := weight_at_least_one_graph_evaluation_list_bounds y
    omega

theorem rule_evaluation_bound_graph_evaluation_list_bounds : rule_evaluation_bound_local_field_graph_evaluation := by
  intro T hT k' hk r hr
  have h_k_le_d : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have h_holds_free_eval : (r.K T.o).holds_free_lattice_evaluation (bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol T.k) := boolean_formula.holds_free_lattice_evaluation.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have sup_list_bound : (boolean_formula.supList (boolean_formula.atom (bounded_height_framework.move_type.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ boolean_formula.atom (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ)))).holds_free_lattice_evaluation (bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol T.k) := h_holds_free_eval
  have hKs := (boolean_formula.list_operation_preserves_predicate _ _ _).1 sup_list_bound
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have log_height_upper_bound_height_bounds_and_monotonicity : expression_node_count (r.K T.o) ≤ T.k :=
    (list_element_le_sum_graph_evaluation_list_bounds_3 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : expression_node_count (boolean_formula.supList (boolean_formula.atom (bounded_height_framework.move_type.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ boolean_formula.atom (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := log_height_upper_bound_height_bounds_and_monotonicity
  refine ⟨boolean_formula.holds_free_lattice_evaluation.mono (height_one_condition_monotone hk) hS, boolean_formula.holds_free_lattice_evaluation.mono (height_one_condition_monotone hk) h_holds_free_eval, log_height_upper_bound_height_bounds_and_monotonicity, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := list_length_le_max_weight (boolean_formula.atom (bounded_height_framework.move_type.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ boolean_formula.atom (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ boolean_formula.atom (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ boolean_formula.atom (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.holds_free_lattice_evaluation (bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol T.k) ∧
        (boolean_formula.atom (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ)) : boolean_formula (bounded_height_framework.move_type T.ι T.V)).holds_free_lattice_evaluation (bounded_height_framework.move_type.valid_encoding_structure_conditional_midpoint_protocol T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], boolean_formula.holds_free_lattice_evaluation.mono (height_one_condition_monotone hk) hw'.1, ?_, ?_⟩
    · have h1 := max_weight_dominates_list_elements (boolean_formula.atom (bounded_height_framework.move_type.c r.ω r.γ)) _ _ hmem
      have h2 : expression_node_count f.P ≤ expression_node_count (f.P ⊓ boolean_formula.atom (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (expression_node_count f.P) (expression_node_count (boolean_formula.atom (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans h_k_le_d⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))

end bounded_height_framework.E.local_field_graph_evaluation.approximation_transfer_3
