module
public import Proofs.cone_matrix_frobenius
public import Proofs.moment_double_factorial
public import Proofs.p_adic_variance_bound
public import Proofs.uniform_random_variable_equiv
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def cone_difference_of_sieve_constructions (D : dense_data_structure W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  span_of_finset_pairwise (Finset.range n) (fun i => D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)) ⊞₂
    span_of_finset_pairwise (Finset.range n) fun i => D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c i)) (one_point_swap_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v)

theorem sieve_construction_is_valid {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (i : ℕ) : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold additive_combinatorics_sieve.predicate_monotone_in_radius_v2
  by_cases h : μ ∈ support_interval p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; exact zero_le

variable [W.IsDense] (S : zeta_measure_structure D)

theorem reduction_at_n_is_identity {n : ℕ} (E : saturation_set → ZMod (p ^ n)) : truncated_composition_in_kernel p n ∘ E = E := by
  funext ω
  simp [truncated_composition_in_kernel, ZMod.natCast_zmod_val]

theorem sieve_value_is_bounded {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    stabilizer_of_coloring E (mollifier_function_construction S n a E) := by
  have h := (cone_level_compatibility S ha le_rfl hE).1
  rwa [reduction_at_n_is_identity] at h

theorem cone_element_satisfies_sieve_property {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop (n + 1) c)
    {E₁ E₂ : saturation_set → ZMod (p ^ (n + 1))} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    probabilistic_independence_bounds.witt_congruence_pair (multilinear_form_from_evaluations W (n + 1) ![E₁, E₂]) (cone_construction_cone_evaluation_decomposition_2 S (n + 1) a c E₁ E₂ v) (cone_difference_of_sieve_constructions D (n + 1) a c E₁ E₂ v) := by
  have trunc_error_bound_2 : proper_analytic_action_data fun ω α => ![E₁, E₂] α ω := proper_analytic_action_data.vec_pair hE
  have hl := (single_update_comb_eq (p := p) hE v).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.prime_bound_3
  let γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i), fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c i)]
  let x : Fin 2 → W.M.F := ![mollifier_function_construction S (n + 1) a (one_point_linear_combo E₁ E₂ v), mollifier_function_construction S (n + 1) c (one_point_swap_combo E₁ E₂ v)]
  have hγ : ∀ α i, measurable_bdd_above_on_Ico p (γ α i) := by
    intro α i
    fin_cases α
    · exact sieve_construction_is_valid ha i
    · exact sieve_construction_is_valid hc i
  have hx : ∀ α, stabilizer_of_coloring (linear_combination_of_evaluations (cone_matrix_rep (n + 1) v α) ![E₁, E₂]) (x α) := by
    intro α
    fin_cases α
    · simpa [x, cone_matrix_action_on_zero] using sieve_value_is_bounded S ha hl.prod_fst_x
    · simpa [x, cone_matrix_action_on_one] using sieve_value_is_bounded S hc hl.snd
  have box_extension_bound : ∀ α, probabilistic_independence_bounds.witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (n + 1) (linear_combination_of_evaluations (cone_matrix_rep (n + 1) v α) ![E₁, E₂])) (x α)
      (digit_weighted_sum D (n + 1) (γ α) (linear_combination_of_evaluations (cone_matrix_rep (n + 1) v α) ![E₁, E₂])) := by
    intro α
    fin_cases α
    · simpa [x, γ, cone_matrix_action_on_zero] using cone_measure_triple_relation S ha hl.prod_fst_x
    · simpa [x, γ, cone_matrix_action_on_one] using cone_measure_triple_relation S hc hl.snd
  have key := p_adic_lift_bound trunc_error_bound_2 (cone_matrix_rep (n + 1) v) (cone_matrix_is_unit _ v) γ hγ x hx box_extension_bound hp
  rw [modular_pair_constructions.fin2_sum_eq_binary_op, modular_pair_constructions.fin2_sum_eq_binary_op] at key
  simpa [x, γ, cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection, cone_difference_of_sieve_constructions, frobenius_commutes_with_op_zero (Nat.succ_pos n),
    frobenius_commutes_with_op_one (Nat.succ_pos n)] using key

end additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve
