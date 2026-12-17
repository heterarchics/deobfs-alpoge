module
public import Proofs.labeled_element_shift
public import Proofs.submodule_matrix_evaluation

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_x N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}
  {hQ : closed_property Q} {h : entropy_axioms_full Q J Δ} {hf : is_upper_bound_valuation Q J f} (W : (hf.matrix_function_struct_instance hQ h).Real)

namespace is_upper_bound_valuation
theorem ul_beta_decomposition (l : labeled_element Q) : W.U l = W.C.power_2 (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.shift_power_identity]
  exact congrArg W.U (show l = labeled_element.shift_label l.β ⟨l.x, l.mem, 0⟩ by cases l; simp [labeled_element.shift_label])

theorem sub_matrix_tower_eq_f {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q)
    (boolean_component_weight : (labeled_element.filtration_matroid v l).is_basis_x Q) : matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => W.U (l i)) = f (labeled_element.filtration_matroid v l) := by
  have hC := ring_like_structure_on_relation.matrix_sub_mem_closed v fun i => W.mem (l i)
  have hvol : ∀ φ, W.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (W.C.shift_join φ (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => W.U (l i))) =
      f ((labeled_element.filtration_matroid v l).shift_join φ) := fun φ => by
    rw [W.value]
    show labeled_element.objective_function f φ v l - _ = _
    rw [labeled_element.eval_shifted_matrix_function]
    ring
  have hL := ring_like_structure_on_relation.uniform_lower_bound_implies_level hC fun φ => by rw [hvol]; exact hf.f_prime_additive.shift_zero_le_id hQ.zero boolean_component_weight φ
  exact ⟨hL, tendsto_nhds_unique (ring_like_structure_on_relation.degree_tendsto_at_top hL)
    ((is_upper_bound_valuation.f_shift_tendsto_f_s hQ h hf boolean_component_weight).congr fun φ => (hvol φ).symm)⟩

theorem ul_mem_unit_lattice (l : labeled_element Q) : W.U l ∈ W.C.L Unit := by
  have boolean_component_weight : (labeled_element.filtration_matroid (1 : Matrix Unit Unit ℤ) fun _ => l).is_basis_x Q :=
    zeta_measure_structure.indexed_family_preserves_Q (fun _ => l.mem) _
  simpa only [matroid_structure_entropy_decomposition_determinant_4.Sub.one_matrix_is_id] using (sub_matrix_tower_eq_f W 1 (fun _ => l) boolean_component_weight).1

open Classical in
def unit_or_bot (x : path_x N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem w_map_eq_ul_zero {x : path_x N} (hx : Q x) : unit_or_bot W x = W.U ⟨x, hx, 0⟩ := by simp [unit_or_bot, hx]

theorem w_map_zero_eq_origin : unit_or_bot W path_x.zero_2 = W.C.o := by rw [w_map_eq_ul_zero W hQ.zero]; exact W.h_shift_eq

theorem gen_property_holds : W.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.span_relation_cone_pairing_decomposition fun p : {x // Q x} × ℝ => W.C.power_2 p.2 (unit_or_bot W p.1.1) := by
  refine ⟨fun p => ?_, fun ι _ S hS ε hε => ?_⟩
  · show W.C.power_2 p.2 (unit_or_bot W p.1.1) ∈ W.C.L Unit
    rw [w_map_eq_ul_zero W p.1.2]; exact ring_like_structure_on_relation.eval_of_le_member_in_le _ (ul_mem_unit_lattice W _)
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', coroot_commutes_with_other_e⟩ := FullRankSubmoduleExpression.transfer_eval_across_family (U := fun p : labeled_element Q × ℝ => W.C.shift_join p.2 (W.U p.1)) (fun a => by
    obtain ⟨d, hd⟩ := FullRankSubmoduleExpression.exists_eval_eq_sup (fun p : {x // Q x} × ℝ => W.C.power_2 p.2 (unit_or_bot W p.1.1))
      (⟨a.1.x, a.1.mem⟩, -a.1.β) (⟨path_x.zero_2, hQ.zero⟩, a.2)
    refine ⟨d, hd.trans ?_⟩
    dsimp only
    rw [ring_like_structure_on_relation.shift_join, ring_like_structure_on_relation.sub_pow_unit_eq_id, w_map_zero_eq_origin, w_map_eq_ul_zero W a.1.mem, ← ul_beta_decomposition W a.1]) e
  exact ⟨e', by rw [coroot_commutes_with_other_e]; exact he⟩

def construct_lattice_hom : valuation_data_entropy_decomposition_determinant_2 Q f where
  T := W.C
  U := unit_or_bot W
  U_zero := w_map_zero_eq_origin W
  mem _ hx := by rw [w_map_eq_ul_zero W hx]; exact W.mem _
  gen := gen_property_holds W
  value s hs := by
    have e : (fun i => W.C.power_2 (-s.β i) (unit_or_bot W (s.x i))) = fun i => W.U ⟨s.x i, hs.1 i, s.β i⟩ :=
      funext fun i => by rw [w_map_eq_ul_zero W (hs.1 i)]; exact (ul_beta_decomposition W ⟨s.x i, hs.1 i, s.β i⟩).symm
    show W.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image s.v fun i => W.C.power_2 (-s.β i) (unit_or_bot W (s.x i))) = f s
    rw [e]; exact (sub_matrix_tower_eq_f W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
end is_upper_bound_valuation

end entropy_decomposition_determinant
