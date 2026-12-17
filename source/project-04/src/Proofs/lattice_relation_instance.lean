import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem rel_eq_zero_of_le_local_field_graph_evaluation {𝔏 : Type} [Lattice 𝔏] [valued_lattice 𝔏] {a b : 𝔏} (hab : a ≤ b) : valued_lattice.rel a b = 0 := by
  simp [valued_lattice.rel, inf_eq_left.mpr hab]

theorem instance_local_field_graph_evaluation : main_bound_chain_2 := by
  unfold main_bound_chain_2 rule_eval_error_bound
  intro intro_var operator_sum_decomp intro_hypothesis _ x_extra_var hRS hW term_lksdla T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set V_property_from_conditions := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, h_result_14⟩ := hRS T hH.wf r hr
  obtain ⟨result_x, hf_witness⟩ := h_result_14 f hf
  have node_count_bound_2 : expression_node_count f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have apply_lemma := intro_hypothesis T s m hH f.P result_x
  have atom_bound_result := intro_hypothesis T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hf_witness, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have log_height_upper_bound_height_bounds_and_monotonicity : expression_node_count (up T s false f.P) + expression_node_count (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := x_extra_var T s m hH false f.P
    have h2 := x_extra_var T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : expression_node_count (boolean_formula.atom (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ)) : boolean_formula (bounded_height_framework.move_type T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * expression_node_count f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (node_count_bound_2.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * expression_node_count f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.triangle_inequality_sieve_tower_construction_2 r hr f hf S (P ⊓ O) K
  have e2 := L.upper_bound_sieve_tower_construction r hr f hf (P ⊓ O) K
  have inf_le_k : P ⊓ O ≤ K := (term_lksdla T s L.val r).2 f hf
  rw [rel_eq_zero_of_le_local_field_graph_evaluation inf_le_k, mul_zero] at e2
  have eval_rename_sum_inr_eq_aeval_map := L.inf_subadditivity r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have bounded_rational_projection_with_lifting_main_implication_chains := L.triangle_inequality_sieve_tower_construction_2 r hr f hf S V_property_from_conditions O
  have main_implication_chain_main_implication_chains_2 := L.upper_bound_sieve_tower_construction r hr f hf S P
  have nonzero_weight_existence_main_implication_chains_2 := L.upper_bound_sieve_tower_construction r hr f hf S V_property_from_conditions
  have h_weight_2 := operator_sum_decomp T s m dp w ε L hH hε hw r hr f hf
  have opaque_ten_hypothesis_implication_chain := intro_var T s m dp w ε L hε none _ _ apply_lemma atom_bound_result log_height_upper_bound_height_bounds_and_monotonicity
  change L.scaled_chain_ratio_function r f S (P ⊓ O) ≤ L.scaled_chain_ratio_function r f S P + L.scaled_chain_ratio_function r f S O + L.io P O at eval_rename_sum_inr_eq_aeval_map
  change L.io P O ≤ 3 * w * ε at opaque_ten_hypothesis_implication_chain
  change L.scaled_chain_ratio_function r f S K ≤ c * (valued_lattice.rel S P + valued_lattice.rel S V_property_from_conditions) + 10 * w * ε
  rw [mul_add]
  linarith

end bounded_height_framework.E.local_field_graph_evaluation
