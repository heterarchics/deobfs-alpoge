import Proofs.frame_extension_conditions
import Proofs.combined_coverage_conclusion

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds

open Module
open scoped NNReal Classical

open lattice_reduction_dimension_formula in
theorem main_implication_chain_dual_basis_and_approximation : setup_hypotheses_bundle → skeleton_structure → combined_coverage_property → diophantine_approximation_bounds.base_nonzero_condition := by
  intro G K N L Ω F _ _ _ _ _ _ t ht hg C
  have W := (lattice_reduction_dimension_formula.done G K).1
  have teichmuller_rep_eval := fun γ : Ω ≃ₐ[C.N.1] Ω => (W.galois_equivariance_2 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.aeval_intertwining γ⟩ (C.fix γ)).2
  obtain ⟨r, e, he, li, inv, -⟩ := opaque_main_conjecture G.combined_axioms L Ω F t ht hg C (C.X.R 1 0) (G.def_X.h_finite_dim_7 _ _ _)
    fun γ => (teichmuller_rep_eval γ).1 1
  refine ⟨fun b => (prop_j_implication_holds G K N W.frame_sup_norm_reduced_basis_valuation L Ω F t ht hg C b 1 zero_le_one).1, C.N, r, e, he,
    fun γ b b' h a => ((teichmuller_rep_eval γ).2 1 b.1 b'.1 h _).trans (congrArg _ ?_),
    prop_i_implication_main G K N W.frame_sup_norm_reduced_basis_valuation (wronskian_decay_from_box_twist_condition G.def_X) (placeholder_theorem_one G K.gaussSum) L Ω F t ht hg C 1 zero_le_one r e li
      fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  simp only [map_sum, Algebra.smul_def, map_mul, C.aeval_intertwining, inv]

end bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds
