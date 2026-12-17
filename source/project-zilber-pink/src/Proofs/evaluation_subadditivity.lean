module
public import Proofs.local_weight_approximation
public import Proofs.foldr_filter_sum_bounds
public import Proofs.field_pair_relation
public import Proofs.inner_product_bounds
public import Proofs.independent_rename_partition
public import Proofs.event_probability_bounds
public import Proofs.convex_cone_partial_sums

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

namespace evaluation_subadditivity

theorem evaluation_subadditive_over_list_fold (z : w.W.M.F) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    (l.map fun i => fin_sum_inclusion z (u i)).sum ≤ fin_sum_inclusion z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    linarith [additive_pairing z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]

theorem evaluation_subadditive_over_finset_sum (z : w.W.M.F) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    ∑ i ∈ s, fin_sum_inclusion z (u i) ≤ fin_sum_inclusion z (span_of_finset_pairwise s u) := by
  have h := evaluation_subadditive_over_list_fold w z u s.toList
  rw [Finset.sum_map_toList] at h
  exact h

theorem evaluation_additive_under_approximation {n n' : w.W.M.F} (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {σ : Type} (u : σ → w.W.M.F) (l : List σ)
    (hu : ∀ i ∈ l, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (u i)) :
    fin_sum_inclusion n ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => fin_sum_inclusion n (u i)).sum ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact ⟨by simp, (h_le_two_s_minus_t.bilinear_form_tau_equivalence 0).2 (by simp)⟩
  | cons a l ih =>
    have ih' := ih fun i hi => hu i (List.mem_cons_of_mem a hi)
    have ha := hu a List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨by rw [h_le_two_s_minus_t.bilinear_addition_formula ha ih'.2, ih'.1], h_le_two_s_minus_t.between_add_closed ha ih'.2⟩

theorem pairing_with_sum {n n' : w.W.M.F} (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (u i)) : fin_sum_inclusion n (span_of_finset_pairwise s u) = ∑ i ∈ s, fin_sum_inclusion n (u i) := by
  have h := (evaluation_additive_under_approximation w h_le_two_s_minus_t u s.toList fun i hi => hu i (Finset.mem_toList.1 hi)).1
  rw [Finset.sum_map_toList] at h
  exact h

theorem eval_of_zero_weight_is_zero (n : ℕ) : single_weight_integral_sum n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [single_weight_integral_sum]

theorem product_bound_c_times_three_Q_pow_thirteen (sc : sieve_parameter_context) (g : ℝ) (hg : 1 ≤ g) :
    g * (100 * sc.e * sc.T) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 ∧
      g * (100 * sc.e * sc.T ^ 2) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 := by
  have he := sc.chain_edge_lengths_positive
  have hT := sc.sc_T_lower_bound
  have h0 : 0 ≤ g * sc.e * sc.T := by positivity
  have h1 : (1 : ℝ) ≤ 10 * g * sc.T := by nlinarith
  have h2 : 0 ≤ g * sc.e * sc.T ^ 2 := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · nlinarith [mul_le_mul_of_nonneg_left hg h2]

end evaluation_subadditivity

open Classical in
theorem evaluation_close_to_target_within_error {sc : sieve_parameter_context} {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0)
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc i.1.2 (algebraic_closure_Q_in_C i.1.1) (a i.1)) (hc : w.supported_by_K_only ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data X) :
    |fin_sum_inclusion (w.truncated_sum_operator restrict_theta_to_j J γ X) (gamma_condition w.W X) - main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a γ| ≤ o := by
  obtain ⟨B, hB, -⟩ := proper_analytic_action_data.dep_surjective_index hX (modular_update_probability.loc_implies_indep_trivial hX.1)
  have hB' : Setoid.ker X = B.projection_2 := hB
  have h_kernel_bound_4 : gamma_condition w.W X = B.top w.W := by
    unfold gamma_condition partition_block.top; rw [hB']
  have h_le_two_s_minus_t := main_existence_theorem.field_pair_satisfies_condition w.tomasking_structure B
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ restrict_theta_to_j then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have ring_equiv_mul_div_identity : w.truncated_sum_operator restrict_theta_to_j J γ X = span_of_finset_pairwise Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hk : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ restrict_theta_to_j
    · rw [hy]; simp only [dif_pos h]
      exact main_existence_theorem.field_pair_implies_relation w.tomasking_structure B (stabilizer_of_coloring.on ((J ⟨(γ, τ'), h⟩).fix X hX) (show B.kernel_refines_block_move X from hB'.ge))
    · rw [hy]; simp only [dif_neg h]
      exact (h_le_two_s_minus_t.bilinear_form_tau_equivalence 0).2 (by simp)
  have log_height_bound_2 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      |fin_sum_inclusion (B.top w.W) (y τ') - single_weight_integral_sum sc.n (a (γ, τ'))| ≤ 100 * sc.e * sc.T := by
    intro τ' _
    by_cases h : (γ, τ') ∈ restrict_theta_to_j
    · rw [hy]; simp only [dif_pos h]
      rw [hermitian_trace_form_symmetric, ← h_kernel_bound_4]
      exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.cone_value_approximation w (J ⟨(γ, τ'), h⟩) hc hX
    · rw [hy]; simp only [dif_neg h, inner_zero_right_normed_cone_structure_3, ha0 _ h, evaluation_subadditivity.eval_of_zero_weight_is_zero, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) sc.chain_edge_lengths_positive.le) (by linarith [sc.sc_T_lower_bound])
  rw [ring_equiv_mul_div_identity, h_kernel_bound_4, hermitian_trace_form_symmetric, evaluation_subadditivity.pairing_with_sum w h_le_two_s_minus_t _ _ hk, main_construction_data_additive_combinatorics_sieve.sum_local_weights, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum log_height_bound_2).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (evaluation_subadditivity.product_bound_c_times_three_Q_pow_thirteen sc _ hg).1.trans ho

open Classical in
theorem evaluation_lower_bound_via_bilinear_form {sc : sieve_parameter_context} {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0)
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc i.1.2 (algebraic_closure_Q_in_C i.1.1) (a i.1)) (hc : w.supported_by_K_only ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data X) (B : partition_block) (hB : p_adic_norm_formula (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -main_construction_data_additive_combinatorics_sieve.sum_local_weights sc a γ - o ≤ fin_sum_inclusion (w.truncated_sum_operator restrict_theta_to_j J γ X) (B.neg_2 w.W) := by
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ restrict_theta_to_j then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have ring_equiv_mul_div_identity : w.truncated_sum_operator restrict_theta_to_j J γ X = span_of_finset_pairwise Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have log_height_bound_2 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      -single_weight_integral_sum sc.n (a (γ, τ')) - 100 * sc.e * sc.T ^ 2 ≤ fin_sum_inclusion (B.neg_2 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ restrict_theta_to_j
    · rw [hy]; simp only [dif_pos h]
      rw [hermitian_trace_form_symmetric]
      exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_b w (J ⟨(γ, τ'), h⟩) hc hX B hB
    · rw [hy]; simp only [dif_neg h, inner_zero_right_normed_cone_structure_3, ha0 _ h, evaluation_subadditivity.eval_of_zero_weight_is_zero]
      have := sc.chain_edge_lengths_positive
      nlinarith [sq_nonneg sc.T]
  have hs := (Finset.sum_le_sum log_height_bound_2).trans (evaluation_subadditivity.evaluation_subadditive_over_finset_sum w (B.neg_2 w.W) Finset.univ y)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hb := (evaluation_subadditivity.product_bound_c_times_three_Q_pow_thirteen sc _ hg).2
  rw [ring_equiv_mul_div_identity, hermitian_trace_form_symmetric]
  unfold main_construction_data_additive_combinatorics_sieve.sum_local_weights
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift
