import Proofs.transcendence_hypotheses_bundle
import Proofs.frame_solution_finiteness

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scoped Classical

theorem degree_injection_implies_range_finiteness : range_finiteness_from_injection_and_domain := by
  intro o perturbation_weight k K _ _ _ _ X s b hb L
  have pd := perturbation_weight.element_degree_as_nat k K
  have cl := o.extended_scheme_structure_instance.def_X
  have fin := frame_solution_set_finite cl o.val.index_indicator hb L
  have h (c : k) := pd.zeros _ (sub_ne_zero.mpr (frame_point_not_in_base_image X c))
  have le (c : k) : (h c).1.toFinset.card ≤ degree_2 X := by
    rw [← Set.ncard_eq_toFinset_card _ (h c).1]
    refine (h c).2.1.trans ?_
    rw [sub_eq_add_neg, ← map_neg]
    exact (pd.add _ _).trans (by rw [pd.const, (pd.rank _ (frame_point_not_in_base_image X)).1]; rfl)
  refine ⟨fin.toFinset.card, ?_, fun i => fin.toFinset.equivFin.symm i, ?_⟩
  · refine le_trans (Finset.card_le_card (t := Finset.univ.biUnion fun t : Fin s × Fin s × Fin (L + 1) =>
      (h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).1.toFinset) fun y hy => ?_) ?_
    · obtain ⟨h1, -, i, j, l, hl, h2⟩ := fin.mem_toFinset.mp hy
      exact Finset.mem_biUnion.mpr ⟨(i, j, ⟨l, by omega⟩), Finset.mem_univ _,
        (Set.Finite.mem_toFinset _).mpr (h2 ▸ cl.val_residue_approx k K y _ h1)⟩
    · exact (Finset.card_biUnion_le_card_mul _ _ _ fun t _ => le _).trans (by simp [mul_assoc])
  · ext y
    exact ⟨fun ⟨i, e⟩ => e ▸ fin.mem_toFinset.mp (fin.toFinset.equivFin.symm i).2,
      fun hy => ⟨fin.toFinset.equivFin ⟨y, fin.mem_toFinset.mpr hy⟩, by simp⟩⟩

end bounded_height_framework.algebraic_independence_bounding
