module

public import Proofs.submodule_dimension_delta
public import Proofs.relation_measure_decomposition
public import Proofs.lattice_sublattice_norm
public import Proofs.column_truncation_matrices
public import Proofs.subresultant_dual_basis
public import Proofs.padic_submodule_filtration
public import Proofs.padic_val_product_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.cyclotomic_padic_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial padic_submodule_bound
open scoped ENNReal

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem existence_bound_with_epsilon (ℓ : Nat.Primes) {𝔟 : integral_element_structure A.M} (h_basis_le : 𝔟.bdd_above_condition) {b i : ℕ}
    (hb : 1 ≤ b) (main_hypothesis_chain_two_unconditional : b ≤ i) (hi : i ≤ 2 * F.pair_relation_def) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      (A.pl ℓ).T.rel (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => A.stab_preserved_under ℓ (𝔟.truncation_submodule (F.E.g v) b))
          ((A.stab_preserved_under ℓ (𝔟.b e)).map (F.binomial_matrix_step_function_and_node_energy b e) ⊔
            matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => (A.stab_preserved_under ℓ (𝔟.truncation_submodule (F.E.g v) b)).map
              (poly_coeff_matrix_matrix_step_filtration_foundations (((F.node_polynomial_product_step_function_and_node_energy v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) ≤
        ENNReal.ofReal (𝔟.rank_in_subset * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ)) +
          ENNReal.ofReal (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  classical
  have hρ : 0 ≤ 𝔟.rank_in_subset := step_norm_nonneg h_basis_le
  have h_result_13 : ∀ m, 0 ≤ F.p_adic_weight_step_function_and_node_energy ℓ m := fun m => by unfold labeled_edge_structure.p_adic_weight_step_function_and_node_energy; positivity
  have add_order_eq_n : ∀ m : Fin k, 0 ≤ additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b := fun m => additive_combinatorics_sieve.nonneg_additive_combinatorics_sieve_5 ℓ h_basis_le _ _
  choose f' c hc0 h_s_c_ne_zero hqf using fun m => exists_sparse_approximant F ℓ main_hypothesis_chain_two_unconditional hi m
  have hk : 0 < k := by have := F.two_le; omega
  have hS0 : 0 < ∑ m, (F.p_adic_weight_step_function_and_node_energy ℓ m + 1) :=
    Finset.sum_pos (fun m _ => by linarith [h_result_13 m]) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨δ, hδ, h_delta_le_s⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ m, (F.p_adic_weight_step_function_and_node_energy ℓ m + 1) = ε :=
    ⟨ε / ∑ m, (F.p_adic_weight_step_function_and_node_energy ℓ m + 1), div_pos hε hS0, div_mul_cancel₀ ε hS0.ne'⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ e' in Filter.atTop, ∀ m : Fin k,
      b * 𝔟.rank_in_subset - additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b - δ < (A.pl ℓ).T.rank_in_subset (submodule_from_node_exponent F ℓ 𝔟 b e' m) :=
    Filter.eventually_all.2 fun m =>
      (prime_basis_sequence_convergence F ℓ h_basis_le b m).eventually (lt_mem_nhds (by linarith))
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.1 homogeneous_form_eval_diophantine_approximation_main_2
  have h_idempotent := hE E le_rfl
  refine ⟨E + k * b, ?_⟩
  have hJC : ∀ v, submodule_from_vertex F ℓ 𝔟 b v ∈ (A.pl ℓ).T.C (Fin b) := fun v => (A.approx_dual_basis ℓ _).1.1
  have hB : submodule_from_exponent F ℓ 𝔟 b (E + k * b) ⊔ closure_approximable_set F ℓ 𝔟 b i ∈ (A.pl ℓ).T.C (Fin b × Fin k) :=
    ((A.pl ℓ).T.C _).supClosed ((A.pl ℓ).T.map_preserves _ _ (A.approx_dual_basis ℓ _).1.1)
      (product_sub_in_category _ _ fun v => (A.pl ℓ).T.map_preserves _ _ (hJC v))
  have h_bound_cj := sup_le (le_sub_multiplicative_closure_padic_submodule_bound_2 F ℓ 𝔟 b (E + k * b)) (le_sub_multiplicative_closure_padic_submodule_bound_3 F ℓ 𝔟 b i)
  have hsplit := rel_sup_bound_by_sum (A.pl ℓ).T (submodule_from_vertex F ℓ 𝔟 b) hJC hB h_bound_cj _
    (fun m => combined_bound_via_low_projection F ℓ 𝔟 main_hypothesis_chain_two_unconditional (e' := E) (e := E + k * b) le_rfl m)
  have extended_node_to_base : ∀ m : Fin k, (A.pl ℓ).T.rel (submodule_from_vertex F ℓ 𝔟 b m)
      ((submodule_from_node_exponent F ℓ 𝔟 b E m ⊔ (submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations (node_polynomial_product_padic_submodule_bound F b i m) b b)).map
        (poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_over_nodes F b m) b b)) ≤
      ENNReal.ofReal (padicValInt ℓ ((product_polynomial_over_nodes F b m).coeff 0) * (b * 𝔟.rank_in_subset)) +
        ENNReal.ofReal (F.p_adic_weight_step_function_and_node_energy ℓ m * (additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b + δ)) := by
    intro m
    refine (relation_bound_padic_val F ℓ h_basis_le m ((A.pl ℓ).T.map_preserves _ _ (A.approx_dual_basis ℓ _).1.1)
      (local_bound_le_global_bound F ℓ 𝔟 b E m) (product_polynomial_over_nodes F b m) (node_polynomial_product_padic_submodule_bound F b i m) (f' m) (coeff_zero_nonzero_padic_submodule_bound F b m)
      (hc0 m) (hqf m)).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h_idempotent m
    have h3 : 0 ≤ additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b + δ := by linarith [add_order_eq_n m]
    calc ((padicValInt ℓ (c m) : ℕ) : ℝ) * (b * 𝔟.rank_in_subset - (A.pl ℓ).T.rank_in_subset (submodule_from_node_exponent F ℓ 𝔟 b E m))
        ≤ ((padicValInt ℓ (c m) : ℕ) : ℝ) * (additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ F.p_adic_weight_step_function_and_node_energy ℓ m * (additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_right (h_s_c_ne_zero m) h3
  have h_sum_bound_23 : ∑ m, (padicValInt ℓ ((product_polynomial_over_nodes F b m).coeff 0) : ℝ) * (b * 𝔟.rank_in_subset) =
      𝔟.rank_in_subset * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) := by
    rw [← Finset.sum_mul, sum_padicVal_coeff_zero F ℓ b]
    ring
  have h_sum_eq_3 : ∑ m, F.p_adic_weight_step_function_and_node_energy ℓ m * (additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) ≤
      (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node v : ZMod ℓ) b) + ε := by
    have hle : δ * ∑ m, F.p_adic_weight_step_function_and_node_energy ℓ m ≤ ε := by
      rw [← h_delta_le_s]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => by linarith) hδ.le
    have heq : ∑ m, F.p_adic_weight_step_function_and_node_energy ℓ m * (additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) =
        (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node v : ZMod ℓ) b) + δ * ∑ m, F.p_adic_weight_step_function_and_node_energy ℓ m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    linarith
  show (A.pl ℓ).T.rel (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (submodule_from_vertex F ℓ 𝔟 b)) (submodule_from_exponent F ℓ 𝔟 b (E + k * b) ⊔ closure_approximable_set F ℓ 𝔟 b i) ≤ _
  refine (hsplit.trans (Finset.sum_le_sum fun m _ => extended_node_to_base m)).trans ?_
  rw [Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hρ)),
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (h_result_13 m) (by linarith [add_order_eq_n m])),
    h_sum_bound_23, add_assoc]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal h_sum_eq_3).trans ENNReal.ofReal_add_le)

end spectral_character_approximation.arithmetic_geometry_heights.cyclotomic_padic_bound
