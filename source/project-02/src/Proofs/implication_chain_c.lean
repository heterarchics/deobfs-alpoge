import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.G (partition_block is_norm_on_R2)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

theorem prop_implication_chain_c_holds : prop_implication_chain_c_sieve_bilinear_intersection_axioms := by
  intro existence_special_eigenvector height_bound_bilinear A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := existence_special_eigenvector K.S P (evaluate_z_on_dep K dep z) E hP (((height_bound_bilinear K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.residue_map_abbrev P).act.hom h).app Unit ((K.S.scaled_y0 (evaluate_z_on_dep K dep z) (G.wt dep s t) P E).step b) =
      (K.S.scaled_y0 (evaluate_z_on_dep K dep z) (G.wt dep s t) P E).step b
    rw [← admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes, ← admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.residue_map_abbrev P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_sup_hom_submodule_lattice_action_2, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.residue_map_abbrev P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2, ihx, ihy]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
