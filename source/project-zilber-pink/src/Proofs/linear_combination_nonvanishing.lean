module
public import Proofs.weight_function_validity
public import Proofs.dense_module_evaluation_4
public import Proofs.dense_orbit_bracket_invariance
public import Proofs.onepoint_probabilistic_bounds
public import Proofs.convolution_shift_compat_2
public import Proofs.uniform_random_variable_equiv

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime]

theorem linear_combination_additive_combinatorics_sieve (v : ZMod p) :
    four_point_cayley_matrix p (Function.Embedding.refl ℕ) (e p 0 + v • e p 1) = fun ω => submodule_finite_support_basis p 0 ω + v * submodule_finite_support_basis p 1 ω := by
  rw [binary_form_additive, eval_smul_probabilistic_independence_bounds_3]
  simp only [e, eval_single_probabilistic_independence_bounds]
  rfl

theorem one_point_embedding_nonzero (v : ZMod p) : (e p 0 + v • e p 1 : finsupp_zmod_p p) ≠ 0 := by
  intro h
  have := congrArg (fun f : finsupp_zmod_p p => f 0) h
  simp [e] at this

theorem single_update_comb_eq (v : ZMod p) : proper_analytic_action_data fun ω => submodule_finite_support_basis p 0 ω + v * submodule_finite_support_basis p 1 ω := by
  rw [← linear_combination_additive_combinatorics_sieve]
  exact dense_module_embedding.nonzero_embedded_is_nonzero (one_point_embedding_nonzero v)

theorem exists_local_function_product : proper_analytic_action_data (pair_height_add (submodule_finite_support_basis p 0) (submodule_finite_support_basis p 1)) := by
  have h := dense_module_embedding.lin_indep_pair_nonzero (p := p) (ι := Function.Embedding.refl ℕ) dense_module_embedding.basis_elements_lin_indep
  simpa only [e, eval_single_probabilistic_independence_bounds, Function.Embedding.refl_apply] using h

theorem dense_subspace_counting_identity {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (v : ZMod p) :
    lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations (D.B (Function.Embedding.refl ℕ)) γ (v : OnePoint (ZMod p)) =
      D.convolution_decomposition_under_partition γ fun ω => submodule_finite_support_basis p 0 ω + v * submodule_finite_support_basis p 1 ω := by
  show (D.B (Function.Embedding.refl ℕ)).F γ (e p 0 + v • e p 1) = _
  rw [D.link _ γ _ hγ (one_point_embedding_nonzero v), linear_combination_additive_combinatorics_sieve]

end additive_combinatorics_sieve
