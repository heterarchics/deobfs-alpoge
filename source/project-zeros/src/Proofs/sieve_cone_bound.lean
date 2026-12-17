module
public import Proofs.cone_matrix_frobenius
public import Proofs.cone_measure_moment
public import Proofs.padic_function_variance
public import Proofs.uniform_random_var_equiv
public import Proofs.finset_sum_pair_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def cone_difference_of_sieve_constructions (D : dense_data_structure W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  span_of_finset_pairwise (Finset.range n) (fun i => D.filter_set_def (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (one_point_linear_combo (tensor_decomposition_constrained p i ∘ E₁) (tensor_decomposition_constrained p i ∘ E₂) v)) ⊞₂
    span_of_finset_pairwise (Finset.range n) fun i => D.filter_set_def (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (one_point_swap_combo (tensor_decomposition_constrained p i ∘ E₁) (tensor_decomposition_constrained p i ∘ E₂) v)

theorem sieve_construction_is_valid {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (i : ℕ) : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
  by_cases h : μ ∈ open_interval_one_to_p p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; exact zero_le

variable [W.IsDense] (S : zeta_measure_structure D)

theorem reduction_at_n_is_identity {n : ℕ} (E : product_finite_type → ZMod (p ^ n)) : residual_map p n ∘ E = E := by
  funext ω
  simp [residual_map, ZMod.natCast_zmod_val]

theorem sieve_value_is_bounded {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    stabilizer_of_coloring E (mollifier_function_construction S n a E) := by
  have h := (cone_level_compatibility S ha le_rfl hE).1
  rwa [reduction_at_n_is_identity] at h

theorem cone_element_satisfies_sieve_property {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop (n + 1) c)
    {E₁ E₂ : product_finite_type → ZMod (p ^ (n + 1))} (hE : uniform_random_variable (shifted_pair E₁ E₂)) (v : OnePoint (ZMod p)) :
    probabilistic_independence_bounds.corner_distance_structure (multilinear_form_from_evaluations W (n + 1) ![E₁, E₂]) (cone_construction_cone_evaluation_decomposition_2 S (n + 1) a c E₁ E₂ v) (cone_difference_of_sieve_constructions D (n + 1) a c E₁ E₂ v) := by
  have trunc_error_bound : uniform_random_variable fun ω α => ![E₁, E₂] α ω := uniform_random_variable.vec_pair hE
  have hl := (single_update_comb_eq (p := p) hE v).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.prime_bound_2
  let γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i), fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)]
  let x : Fin 2 → W.M.F := ![mollifier_function_construction S (n + 1) a (one_point_linear_combo E₁ E₂ v), mollifier_function_construction S (n + 1) c (one_point_swap_combo E₁ E₂ v)]
  have hγ : ∀ α i, measurable_bdd_above_on_Ico p (γ α i) := by
    intro α i
    fin_cases α
    · exact sieve_construction_is_valid ha i
    · exact sieve_construction_is_valid hc i
  have hx : ∀ α, stabilizer_of_coloring (integral_step_def (cone_matrix_rep (n + 1) v α) ![E₁, E₂]) (x α) := by
    intro α
    fin_cases α
    · simpa [x, cone_matrix_action_on_zero] using sieve_value_is_bounded S ha hl.fst_2
    · simpa [x, cone_matrix_action_on_one] using sieve_value_is_bounded S hc hl.snd
  have box_extension_bound : ∀ α, probabilistic_independence_bounds.corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (n + 1) (integral_step_def (cone_matrix_rep (n + 1) v α) ![E₁, E₂])) (x α)
      (digit_weighted_sum D (n + 1) (γ α) (integral_step_def (cone_matrix_rep (n + 1) v α) ![E₁, E₂])) := by
    intro α
    fin_cases α
    · simpa [x, γ, cone_matrix_action_on_zero] using cone_measure_triple_relation S ha hl.fst_2
    · simpa [x, γ, cone_matrix_action_on_one] using cone_measure_triple_relation S hc hl.snd
  have key := p_adic_lift_bound trunc_error_bound (cone_matrix_rep (n + 1) v) (cone_matrix_is_unit _ v) γ hγ x hx box_extension_bound hp
  rw [modular_pair_constructions.finset_sum_split_two, modular_pair_constructions.finset_sum_split_two] at key
  simpa [x, γ, cone_construction_cone_evaluation_decomposition_2, approximation_step_frobenius_approximation_convergence, cone_difference_of_sieve_constructions, frobenius_commutes_with_op_zero (Nat.succ_pos n),
    frobenius_commutes_with_op_one (Nat.succ_pos n)] using key

end additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve
