module

public import Proofs.labeled_matrix_solution
public import Proofs.matrix_eval_decomposition

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_2 N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}
  {hQ : closed_property Q} {h : full_reduction_structure_axioms Q J Δ} {hf : is_upper_bound_valuation Q J f} (W : (hf.construct_weighted_sum_instance hQ h).Real)

namespace is_upper_bound_valuation
theorem unit_shift_decomposition (l : labeled_element Q) : W.U l = W.C.power_2 (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.shift_power_identity]
  exact congrArg W.U (by simp [is_upper_bound_valuation.construct_weighted_sum_instance, labeled_element.shift_label])

theorem sub_matrix_unit_property {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → labeled_element Q)
    (frame_derivative_formula : (labeled_element.filtration_matroid v l).good_hypotheses Q) : matroid_structure_entropy_decomposition_determinant_2.Sub.span_closed v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.span_closed v fun i => W.U (l i)) = f (labeled_element.filtration_matroid v l) := by
  have e : ∀ φ, W.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (W.C.shift_join φ (matroid_structure_entropy_decomposition_determinant_2.Sub.span_closed v fun i => W.U (l i))) = f ((labeled_element.filtration_matroid v l).shift_join φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (labeled_element.objective_function_unfold φ v l))
  have hL := ring_like_structure_on_relation.mem_level_set_of_uniform_rank_bound (ring_like_structure_on_relation.matrix_sub_cone_member_in_cone v fun i => W.mem (l i))
    fun φ => (hf.f_is_additive.f_monotone_in_scaling hQ.zero frame_derivative_formula φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((ring_like_structure_on_relation.degree_continuous_at_top hL).congr e) (hf.f_scaling_tendsto hQ h frame_derivative_formula)⟩

theorem unit_in_lattice (l : labeled_element Q) : W.U l ∈ W.C.L Unit := by
  have := (sub_matrix_unit_property W 1 (fun _ : Unit => l) (zeta_function_structure.satisfies_of_family (fun _ => l.mem) _)).1
  rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.one_matrix_is_id] at this

open Classical in
def unit_or_bot (x : path_2 N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem unit_or_bot_positive_case {x : path_2 N} (hx : Q x) : unit_or_bot W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem unit_or_bot_zero_case : unit_or_bot W path_2.zero_2 = W.C.o := (unit_or_bot_positive_case W hQ.zero).trans W.h_shift_eq

theorem generator_property : W.C.tonorm_structure_entropy_decomposition_determinant.good_element_structure_derivation_valuation_approximation fun p : {x // Q x} × ℝ => W.C.power_2 p.2 (unit_or_bot W p.1.1) := by
  refine ⟨fun p => ring_like_structure_on_relation.eval_of_le_member_in_le _ (unit_or_bot_positive_case W p.1.2 ▸ unit_in_lattice W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', coroot_commutes_with_other_e⟩ := FullRankSubmoduleExpression.alg_hom_evaluation_formula (V := fun p : {x // Q x} × ℝ => W.C.power_2 p.2 (unit_or_bot W p.1.1))
    (U := fun p : labeled_element Q × ℝ => W.C.shift_join p.2 (W.U p.1)) (fun p => by
      have := FullRankSubmoduleExpression.exists_upper_sup (fun p : {x // Q x} × ℝ => W.C.power_2 p.2 (unit_or_bot W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [unit_or_bot_zero_case, unit_or_bot_positive_case W p.1.mem, ← unit_shift_decomposition, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id W.C.o] at this) e
  exact ⟨e', coroot_commutes_with_other_e ▸ he⟩

def instance_unit_lattice_valuation : valuation_data_entropy_decomposition_determinant_2 Q f where
  T := W.C
  U := unit_or_bot W
  U_zero := unit_or_bot_zero_case W
  mem _ hx := unit_or_bot_positive_case W hx ▸ W.mem _
  gen := generator_property W
  value s hs := by
    have := (sub_matrix_unit_property W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [unit_shift_decomposition W ⟨_, _, s.β _⟩, ← unit_or_bot_positive_case] at this
    exact this
end is_upper_bound_valuation

end entropy_decomposition_determinant
