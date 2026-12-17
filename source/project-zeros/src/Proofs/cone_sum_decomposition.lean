module
public import Proofs.cone_eval_mod_p
public import Proofs.cone_measure_telescoping
public import Proofs.witt_vector_frobenius
public import Proofs.cone_construction_properties
public import Proofs.independence_factorization
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_sum_decomposition_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)

theorem cone_pairing_formula {σ Δ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A α)) {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) {Y : product_finite_type → Δ} (hY : Indep E Y) :
    inner_product_form (kernel_quotient_path_construction W (shifted_pair E Y)) (additive_combinatorics_sieve.Cone.cone_module_from_family S n A E) = ∑ α, additive_combinatorics_sieve.Cone.top_val p n (A α) := by
  have h_k_exists_2 := (indep_pi_iff (E := fun α ω => E ω α)).1 hE
  have key := full_fold_box_metric_identities (Z := fun α ω => E ω α) (Z' := Y) h_k_exists_2.2 hY
    (fun α => (S.cone_nonempty_and_members_in_E (h_k_exists_2.1 α)).1.cone_mem_cone) (fun α x hx => (S.cone_nonempty_and_members_in_E (h_k_exists_2.1 α)).2 x hx)
    (x := fun α => kernel_quotient_path_construction W fun ω => E ω α) (x' := fun α => additive_combinatorics_sieve.mollifier_function_construction S n (A α) fun ω => E ω α)
    (fun α => Cone.gen (Or.inr (Or.inr rfl))) (fun α => additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (hA α))
    (W_Z_satisfies_predicate hY.2.1) ((fixed_set_of_cocycle_nonempty_closed Y).1.zero)
  have h_kernel_bound_2 : kernel_quotient_path_construction W E = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction W fun ω => E ω α :=
    indep_conditional_expectation_factorization (e := fun α ω => E ω α) hE Finset.univ fun ω ω' => by
      simp only [Finset.mem_univ, true_implies]
      exact funext_iff
  have hsum := key.2.2.1
  rw [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero] at hsum
  rw [(indep_pair_map_add_and_orthogonal hY).1, h_kernel_bound_2, additive_combinatorics_sieve.Cone.cone_module_from_family, hsum]
  exact Finset.sum_congr rfl fun α _ => additive_combinatorics_sieve.Cone.cone_inner_product_with_W S (hA α) (h_k_exists_2.1 α)

end spectral_character_approximation.cone_evaluation_bounds.cone_sum_decomposition_2
