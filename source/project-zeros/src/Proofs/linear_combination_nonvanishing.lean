module
public import Proofs.weight_function_validity
public import Proofs.dense_module_evaluation
public import Proofs.dense_orbit_transform
public import Proofs.onepoint_weighted_sum_bounds
public import Proofs.convolution_shift_compat
public import Proofs.uniform_random_var_equiv

@[expose] public section

open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime]

theorem linear_combination_additive_combinatorics_sieve (v : ZMod p) :
    submodule_x p (Function.Embedding.refl ℕ) (e p 0 + v • e p 1) = fun ω => crt_push_filter p 0 ω + v * crt_push_filter p 1 ω := by
  rw [binary_form_additive, eval_smul_probabilistic_independence_bounds_3]
  simp only [e, eval_single_probabilistic_independence_bounds]
  rfl

theorem one_point_embedding_nonzero (v : ZMod p) : (e p 0 + v • e p 1 : finsupp_zmod_p p) ≠ 0 := by
  intro h
  have := congrArg (fun f : finsupp_zmod_p p => f 0) h
  simp [e] at this

theorem single_update_comb_eq (v : ZMod p) : uniform_random_variable fun ω => crt_push_filter p 0 ω + v * crt_push_filter p 1 ω := by
  rw [← linear_combination_additive_combinatorics_sieve]
  exact dense_module_embedding.nonzero_embedded_is_nonzero (one_point_embedding_nonzero v)

theorem exists_local_function_product : uniform_random_variable (shifted_pair (crt_push_filter p 0) (crt_push_filter p 1)) := by
  have h := dense_module_embedding.indep_pair_uniform (p := p) (ι := Function.Embedding.refl ℕ) dense_module_embedding.basis_elements_lin_indep
  simpa only [e, eval_single_probabilistic_independence_bounds, Function.Embedding.refl_apply] using h

theorem dense_subspace_counting_identity {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (v : ZMod p) :
    lipschitz_homomorphism_fiber_function.integral_step_def (D.B (Function.Embedding.refl ℕ)) γ (v : OnePoint (ZMod p)) =
      D.filter_set_def γ fun ω => crt_push_filter p 0 ω + v * crt_push_filter p 1 ω := by
  show (D.B (Function.Embedding.refl ℕ)).F γ (e p 0 + v • e p 1) = _
  rw [D.link _ γ _ hγ (one_point_embedding_nonzero v), linear_combination_additive_combinatorics_sieve]

end additive_combinatorics_sieve
