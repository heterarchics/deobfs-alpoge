module
public import Proofs.dense_orbit_transform
public import Proofs.independence_factorization
public import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_basis_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space dense_module_embedding

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)

theorem cone_basis_existence_2 {e f : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e f)) :
    ∃ B : admissible_data_probabilistic_independence_bounds p W.M, B.m = D.m ∧ ∀ γ (d : finsupp_zmod_p p), measurable_bdd_above_on_Ico p γ → d ≠ 0 → support_bounded_by_range_probabilistic_independence_bounds_3 p 2 d →
      B.F γ d = D.filter_set_def γ fun ω => ∑ α : Fin 2, d α * (![e, f] : Fin 2 → product_finite_type → ZMod p) α ω := by
  have hE : uniform_random_variable fun ω α => (![e, f] : Fin 2 → product_finite_type → ZMod p) α ω := equidistributed_pair_iff.2 he
  obtain ⟨matrix_block_diagonal_support, hb_cast_k⟩ := uniform_random_variable.exists_basis_x hE
  obtain ⟨B, hm, hF, -⟩ := D.exists_base_prime_decomposition hE hb_cast_k
  exact ⟨B, hm, hF⟩

end additive_combinatorics_sieve.Cone.cone_basis_existence
