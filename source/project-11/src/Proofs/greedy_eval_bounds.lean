import Proofs.extended_graph_local_field

noncomputable section

namespace multivariate_polynomial_homogeneous.sieve_main_bounds
open entropy_decomposition_determinant bounded_height_framework bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)

private theorem greedy_eval_bound (T : bounded_height_framework.problem_data) (s : scale_params) {𝔏 : Type} [Lattice 𝔏]
    (val : good_point_structure_auxiliary_data_good_points T → 𝔏) (a : bounded_height_framework.move_type T.ι (witt_vector_family T)) :
    (G.scale_params.S T.dep s a).eval val ≤ (G.scale_params.M T.dep s : boolean_formula (good_point_structure_auxiliary_data_good_points T)).eval val := by
  cases a <;>
  · rw [G.scale_params.S, boolean_formula.eval_sup, boolean_formula.eval_inf, G.scale_params.computable_with_exp_bound, boolean_formula.eval_inf]
    exact sup_le inf_le_left inf_le_left

theorem up_eval_le_goal_eval (T : bounded_height_framework.problem_data) (s : scale_params) {𝔏 : Type} [Lattice 𝔏]
    (val : good_point_structure_auxiliary_data_good_points T → 𝔏) (b : Bool) (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)) :
    (up T s b x).eval val ≤ (G.scale_params.M T.dep s : boolean_formula (good_point_structure_auxiliary_data_good_points T)).eval val := by
  rw [up, boolean_formula.eval_bind_free_lattice_evaluation]
  induction x with
  | atom a => exact greedy_eval_bound T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem goal_eval_le_unit_vector_eval (T : bounded_height_framework.problem_data) (s : scale_params) {𝔏 : Type} [Lattice 𝔏]
    (val : good_point_structure_auxiliary_data_good_points T → 𝔏) (β : G.partition_block T.dep) :
    (G.scale_params.M T.dep s : boolean_formula (good_point_structure_auxiliary_data_good_points T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have h_free_lattice_eval (β : G.partition_block T.dep) :
      (G.scale_params.atom_meet T.dep s β : boolean_formula (good_point_structure_auxiliary_data_good_points T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [G.scale_params.atom_meet, boolean_formula.eval_inf, boolean_formula.eval_atom, boolean_formula.eval_atom]
    exact inf_le_right
  unfold G.scale_params.M
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (h_free_lattice_eval β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((boolean_formula.append_eval_le_iff val).1 le_rfl).1
    · exact ((boolean_formula.append_eval_le_iff val).1 le_rfl).2 _ (List.mem_map_of_mem hm)

theorem atom_and_pair_eval_le_K_eval (T : bounded_height_framework.problem_data) (s : scale_params) {𝔏 : Type} [Lattice 𝔏]
    (val : good_point_structure_auxiliary_data_good_points T → 𝔏) (r : bounded_height_framework.rule_2 T.ι T.V) :
    (up T s false (.atom (.c r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, boolean_formula.eval_bind_free_lattice_evaluation]
  refine ⟨((boolean_formula.cons_eval_le_iff_free_lattice_evaluation_2 _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← boolean_formula.eval_inf]
  exact ((boolean_formula.cons_eval_le_iff_free_lattice_evaluation_2 _).1 le_rfl).2 _ (List.mem_map_of_mem hf)

end multivariate_polynomial_homogeneous.sieve_main_bounds
