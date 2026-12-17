import Proofs.bound_growth_evaluation

namespace bounded_height_framework_2.E.local_field_graph_evaluation.approximation_transfer_3
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem list_element_le_sum_graph_evaluation_list_bounds_2 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (list_element_le_sum_graph_evaluation_list_bounds_2 l x hx).trans (Nat.le_add_left _ _)

theorem list_map_sum_monotone {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (list_map_sum_monotone c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem flat_map_sum_bound_graph_evaluation_list_bounds {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flat_map_sum_bound_graph_evaluation_list_bounds g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem elementary_result_placeholder : main_hypothesis_bundle_local_field_graph_evaluation := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have holds_free_lattice_eval : ∀ r ∈ T.rules, (up T s true r.S).holds_free_lattice_evaluation (tale_point_data.density_condition_good_points_density T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have h_rules_hold_free : ∀ r ∈ T.rules, (up T s false (r.K T.o)).holds_free_lattice_evaluation (tale_point_data.density_condition_good_points_density T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have holds_free_evaluation : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).holds_free_lattice_evaluation (tale_point_data.density_condition_good_points_density T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have h_rule_prop : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).holds_free_lattice_evaluation (tale_point_data.density_condition_good_points_density T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have cubic_diophantine_bound_for_helper_fn : ∀ x ∈ feasible_set_def T s, x.holds_free_lattice_evaluation (tale_point_data.density_condition_good_points_density T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact holds_free_lattice_eval r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨holds_free_lattice_eval r hr, h_rules_hold_free r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨holds_free_lattice_eval r hr, holds_free_evaluation r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨holds_free_lattice_eval r hr, h_rule_prop r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ (b : Bool) x, expression_node_count (up T s b x) ≤ c * expression_node_count x := fun b x => hW T s m h b x
  have h_sum_filter : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          expression_node_count).sum ≤ c * (3 * expression_node_count (r.K T.o)) := by
    intro r hr
    have hS1 : expression_node_count (up T s true r.S) ≤ c := by simpa [rule_2.S, expression_node_count] using homogeneous_poly_norm_bound_variety_ideal_tools true r.S
    have hK := homogeneous_poly_norm_bound_variety_ideal_tools false (r.K T.o)
    have intertwining_structured_decomposition_partition_3 : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          expression_node_count).sum ≤ (r.pl.map fun f => c * (expression_node_count f.P + 1 + 1 + 1)).sum := by
      refine flat_map_sum_bound_graph_evaluation_list_bounds _ _ _ r.pl fun f _ => ?_
      have h1 := homogeneous_poly_norm_bound_variety_ideal_tools false f.P
      have h2 : expression_node_count (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [expression_node_count] using homogeneous_poly_norm_bound_variety_ideal_tools true (.atom (.t r.z {f.ϖ} r.θ))
      show expression_node_count (up T s true r.S) + expression_node_count (up T s false f.P) +
        (expression_node_count (up T s true r.S) + expression_node_count (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have log_height_upper_bound_height_bounds_and_monotonicity := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => expression_node_count f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (expression_node_count f.P + 1)).sum :=
      list_map_sum_monotone _ _ r.pl fun f _ => by
        have := entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.node_count_at_least_one f.P
        omega
    rw [List.sum_map_mul_left] at intertwining_structured_decomposition_partition_3 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * expression_node_count (r.K T.o) = c + c * (r.pl.map fun f => expression_node_count f.P + 1).sum := by rw [log_height_upper_bound_height_bounds_and_monotonicity]; ring
    have e0 : expression_node_count (up T s true r.S ⊓ up T s false (r.K T.o)) =
        expression_node_count (up T s true r.S) + expression_node_count (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have h_sum_bound_12 : ((feasible_set_def T s).map expression_node_count).sum ≤ 35 * m ^ 3 := by
    have h1 := flat_map_sum_bound_graph_evaluation_list_bounds _ expression_node_count (fun r => c * (3 * expression_node_count (r.K T.o))) T.rules h_sum_filter
    have h2 : (T.rules.map fun r => c * (3 * expression_node_count (r.K T.o))).sum = c * 3 * (T.rules.map fun r => expression_node_count (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((feasible_set_def T s).map expression_node_count).sum ≤ c * 3 * (T.rules.map fun r => expression_node_count (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨cubic_diophantine_bound_for_helper_fn x hx, (list_element_le_sum_graph_evaluation_list_bounds_2 _ _ (List.mem_map_of_mem hx)).trans h_sum_bound_12⟩, h_sum_bound_12, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ feasible_set_def T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end bounded_height_framework_2.E.local_field_graph_evaluation.approximation_transfer_3
