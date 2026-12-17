import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework_2.E.local_field_graph_evaluation.approximation_transfer_3
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)

theorem eval_le_M (T : bounded_height_framework_2.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) {𝔏 : Type} [Lattice 𝔏] (val : tale_point_data T → 𝔏) :
    (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound T.dep s (V := valuation_ring_structure T)).eval val ≤ (G.ultrafilter_limit_structure_reduction_valuation_roth.M T.dep s (V := valuation_ring_structure T)).eval val := by
  rw [G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound, galois_setting.eval_inf]
  exact inf_le_left

theorem eval_S_le_M (T : bounded_height_framework_2.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) {𝔏 : Type} [Lattice 𝔏] (val : tale_point_data T → 𝔏)
    (a : bounded_height_framework_2.move_type T.ι (valuation_ring_structure T)) :
    (G.ultrafilter_limit_structure_reduction_valuation_roth.S T.dep s a).eval val ≤ (G.ultrafilter_limit_structure_reduction_valuation_roth.M T.dep s (V := valuation_ring_structure T)).eval val := by
  cases a <;>
  · rw [G.ultrafilter_limit_structure_reduction_valuation_roth.S, galois_setting.eval_sup, galois_setting.eval_inf]
    exact sup_le inf_le_left (eval_le_M T s val)

theorem up_eval_leq_M_eval_graph_evaluation_list_bounds : up_eval_leq_M_eval_local_field_graph_evaluation := by
  intro T s 𝔏 _ val b x
  rw [up, galois_setting.eval_bind_one_eq_ev_compose]
  induction x with
  | atom a => exact eval_S_le_M T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem eval_le_single_valuation (T : bounded_height_framework_2.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) {𝔏 : Type} [Lattice 𝔏] (val : tale_point_data T → 𝔏)
    (β : G.partition_block T.dep) :
    (G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair T.dep s β (V := valuation_ring_structure T)).eval val ≤ val ⟨(0 : valuation_ring_structure T), 0, Pi.single β 1, 0⟩ := by
  rw [G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair, galois_setting.eval_inf, galois_setting.eval_atom, galois_setting.eval_atom]
  exact inf_le_right

theorem M_eval_leq_single_graph_evaluation_list_bounds : M_eval_leq_single_local_field_graph_evaluation := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.partition_block T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.ultrafilter_limit_structure_reduction_valuation_roth.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (galois_setting.append_eval_le_iff val).1
      (le_refl ((galois_setting.infList (G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair T.dep s β₀ (V := valuation_ring_structure T)) (l.map (G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (eval_le_single_valuation T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (eval_le_single_valuation T s val _)

end bounded_height_framework_2.E.local_field_graph_evaluation.approximation_transfer_3
