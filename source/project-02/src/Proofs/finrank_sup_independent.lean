import Proofs.eigenvalue_decomposition

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem objective_function_2.objective_function {L V ι : Type} [Field L] [AddCommGroup V] [Module L V] [Fintype ι] {W : ι → Submodule L V}
    (h : iSupIndep W) [∀ i, Module.Finite L (W i)] : finrank L ↥(⨆ i, W i) = ∑ i, finrank L (W i) := by
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, LinearMap.finrank_range_of_inj h.dfinsupp_lsum_injective]
  exact finrank_directSum L _

theorem hypothesis_c_holds : eigenvalue_decomposition_hypothesis_c := by
  intro L V ι _ _ _ _ ζ T W ind fin hT j
  refine Eq.trans (congrArg (fun U : Submodule L V => finrank L U) ?_)
    (objective_function_2.objective_function (W := fun i => W i ⊓ T.eigenspace (ζ ^ j)) (ind.mono fun _ => inf_le_left))
  refine le_antisymm (fun v frame_derivative_formula => ?_) (iSup_le fun i => inf_le_inf_right _ (le_iSup W i))
  obtain ⟨w, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := univ) W v).1 (by simpa using frame_derivative_formula.1)
  have := (iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero W).1 ind univ (fun i => T (w i) - ζ ^ j • (w i).1)
    (fun i _ => sub_mem (hT i _ (w i).2) ((W i).smul_mem _ (w i).2))
    (by rw [sum_sub_distrib, ← map_sum, ← smul_sum, End.mem_eigenspace_iff.1 frame_derivative_formula.2, sub_self])
  exact sum_mem fun i hi => Submodule.mem_iSup_of_mem i ⟨(w i).2, End.mem_eigenspace_iff.2 (sub_eq_zero.1 (this i hi))⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
