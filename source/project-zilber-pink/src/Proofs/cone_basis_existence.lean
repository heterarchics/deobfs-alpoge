module
public import Proofs.dense_orbit_bracket_invariance
public import Proofs.independence_factorization
public import Proofs.uniform_random_variable_equiv

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_basis_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space dense_module_embedding

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)

theorem cone_basis_existence_2 {e f : saturation_set → ZMod p} (he : proper_analytic_action_data (pair_height_add e f)) :
    ∃ B : admissible_data_probabilistic_independence_bounds p W.M, B.m = D.m ∧ ∀ γ (d : finsupp_zmod_p p), measurable_bdd_above_on_Ico p γ → d ≠ 0 → mem_support_pair p 2 d →
      B.F γ d = D.convolution_decomposition_under_partition γ fun ω => ∑ α : Fin 2, d α * (![e, f] : Fin 2 → saturation_set → ZMod p) α ω := by
  have hE : proper_analytic_action_data fun ω α => (![e, f] : Fin 2 → saturation_set → ZMod p) α ω := equidistributed_pair_iff.2 he
  obtain ⟨matrix_block_diagonal_support, hb_cast_k⟩ := proper_analytic_action_data.exists_basis_x hE
  obtain ⟨B, hm, hF, -⟩ := D.exists_base_prime_decomposition hE hb_cast_k
  exact ⟨B, hm, hF⟩

end additive_combinatorics_sieve.Cone.cone_basis_existence
