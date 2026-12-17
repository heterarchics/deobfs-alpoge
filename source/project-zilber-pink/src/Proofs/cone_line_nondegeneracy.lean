module
public import Proofs.cone_membership_relations
public import Proofs.modular_pair_convolution
public import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

theorem cone_relation.equiv_extension_preserves_injectivity {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L')
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) : proper_analytic_action_data (pair_height_add L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact modular_pair_constructions.unit_matrix_preserves_relation hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

end additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
