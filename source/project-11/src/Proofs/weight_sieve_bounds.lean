import Proofs.sieve_main_bounds_2

noncomputable section

namespace multivariate_polynomial_homogeneous.sieve_main_bounds
open entropy_decomposition_determinant bounded_height_framework
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem monotone_degree_in_k {ι V : Type} {k k' : ℕ} (h : k ≤ k') :
    ∀ a : bounded_height_framework.move_type ι V, a.valid_encoding_structure_conditional_midpoint_protocol k → a.valid_encoding_structure_conditional_midpoint_protocol k'
  | .t _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .c _ _, ⟨hω, h_omega_ge_half, h0, hγ⟩ => ⟨hω, h_omega_ge_half, h0, hγ.trans (by exact_mod_cast h)⟩

private theorem weight_additive_on_meet {α : Type} (x y : boolean_formula α) : expression_node_count (x ⊓ y) = expression_node_count x + expression_node_count y := rfl

private theorem norm_of_fold_add {α : Type} (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    expression_node_count (boolean_formula.supList x₀ l) = (l.map expression_node_count).sum + expression_node_count x₀ := by
  induction l with
  | nil => simp [boolean_formula.supList]
  | cons y l ih =>
    change expression_node_count y + expression_node_count (boolean_formula.supList x₀ l) = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem flat_map_sum_distributivity {α β : Type} (g : α → List β) (c : β → ℕ) (l : List α) :
    ((l.flatMap g).map c).sum = (l.map fun a => ((g a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem rules_boundedness_proved : rules_boundedness := by
  intro T hT k' hk r hr
  have h_k_le_d : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize : expression_node_count (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have h_holds_free_eval : (r.K T.o).holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol T.k) := hK.mono fun _ ha => ha.1
  rw [rule_2.K, boolean_formula.holds_for_cons_iff] at h_holds_free_eval
  obtain ⟨⟨-, -, h_diag_bound, hγ⟩, h_chain_ratio_sum⟩ := h_holds_free_eval
  have h_log_house_bound_7 := hsize
  rw [rule_2.K, norm_of_fold_add] at h_log_house_bound_7
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  refine ⟨hS.mono (monotone_degree_in_k hk), hK.mono fun a ha => monotone_degree_in_k hk a ha.1, hsize, h_diag_bound,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ boolean_formula.atom (move_type.t T.o {f.ϖ} (f.g + r.θ))).map expression_node_count)
      (by simp [module_map_teichmuller.unitary_approximation_setup.node_count_at_least_one])
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f : bounded_height_framework.rule_entry T.ι T.V =>
      f.P ⊓ boolean_formula.atom (move_type.t T.o {f.ϖ} (f.g + r.θ))) hf
    obtain ⟨hP, -, -, bound_result⟩ := h_chain_ratio_sum _ hmem
    have size_param_class := List.le_sum_of_mem (List.mem_map_of_mem (f := expression_node_count) hmem)
    rw [weight_additive_on_meet] at size_param_class
    exact ⟨(hg f hf).2, by linarith, hP.mono (monotone_degree_in_k hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans h_k_le_d⟩⟩

theorem main_implication_chain_proved_sieve_main_bounds : main_implication_chain_sieve_main_bounds := by
  intro hW h_2 h_extra_18 hR hQ T s m h
  have cubic_diophantine_bound_for_helper_fn : ∀ x ∈ sieve_test_list T s, x.holds_free_lattice_evaluation (indexed_family_sieve_main_bounds.valid_params_structure T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    have hS : (lift_family_sieve_main_bounds T s true r.S).holds_free_lattice_evaluation (indexed_family_sieve_main_bounds.valid_params_structure T m) :=
      (h_extra_18 T s m h r.z r.T r.θ (h.problem_valid_2.rule r hr).1).mono
          fun _ ha => ha.1
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨f, hf, rfl | rfl⟩
    · exact hS
    · exact ⟨hS, (h_2 T s m h _ (h.problem_valid_2.rule r hr).2.1).mono fun _ ha => ha.1⟩
    · exact ⟨hS, (h_2 T s m h _ ((hR T h.problem_valid_2 r hr).2 f hf).1).mono fun _ ha => ha.1⟩
    · have ht := ((hQ T h.problem_valid_2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
      exact ⟨hS, (h_extra_18 T s m h r.z {f.ϖ} r.θ ht).mono fun _ ha => ha.1⟩
  set c := 7 * m ^ 2
  have bound_monotone_exponent : ∀ b x, expression_node_count (lift_family_sieve_main_bounds T s b x) ≤ c * expression_node_count x := hW T s m h
  have h_atom_node_count : ∀ b a, expression_node_count (lift_family_sieve_main_bounds T s b (.atom a)) ≤ c := fun b a => by
    simpa [expression_node_count] using bound_monotone_exponent b (.atom a)
  have h_sum_bound_5 : ((sieve_test_list T s).map expression_node_count).sum ≤ 35 * m ^ 3 := calc
    ((sieve_test_list T s).map expression_node_count).sum ≤ (T.rules.map fun r => c * 3 * expression_node_count (r.K T.o)).sum := by
      rw [sieve_test_list, flat_map_sum_distributivity]
      refine List.sum_le_sum fun r hr => ?_
      have hS : expression_node_count (lift_family_sieve_main_bounds T s true r.S) ≤ c := h_atom_node_count true _
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, weight_additive_on_meet, flat_map_sum_distributivity]
      calc _ ≤ c + (c + c * expression_node_count (r.K T.o) + (r.pl.map
          fun f => 2 * c * (expression_node_count f.P + 1)).sum) := by
            refine add_le_add hS (add_le_add (add_le_add hS (bound_monotone_exponent _ _)) (List.sum_le_sum ?_))
            intro f _
            rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
              List.sum_nil, weight_additive_on_meet, weight_additive_on_meet]
            have := bound_monotone_exponent false f.P
            have := h_atom_node_count true (.t r.z {f.ϖ} r.θ)
            have := Nat.mul_le_mul_left c (module_map_teichmuller.unitary_approximation_setup.node_count_at_least_one f.P)
            linarith
        _ = c * 3 * expression_node_count (r.K T.o) := by
            rw [List.sum_map_mul_left, (hR T h.problem_valid_2 r hr).1]
            ring
    _ = c * 3 * (T.rules.map fun r => expression_node_count (r.K T.o)).sum := List.sum_map_mul_left ..
    _ ≤ c * 3 * m := Nat.mul_le_mul_left _ (h.problem_valid_2.size.trans h.tail_span_le_full_span)
    _ = 21 * m ^ 3 := by simp only [c]; ring
    _ ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨fun x hx => ⟨cubic_diophantine_bound_for_helper_fn x hx, (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans h_sum_bound_5⟩,
    h_sum_bound_5, fun r hr => ?_⟩
  have hmem : ∀ x, x ∈ _ → x ∈ sieve_test_list T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun f hf => ⟨hmem _ ?_, hmem _ ?_⟩⟩ <;>
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩))

end multivariate_polynomial_homogeneous.sieve_main_bounds
