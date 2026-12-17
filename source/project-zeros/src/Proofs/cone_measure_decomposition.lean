module
public import Proofs.cone_variance_bound
public import Proofs.cone_membership_construction
public import Proofs.cocycle_interpolation_bounds
public import Proofs.step_function_approximation_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.step_function_approximation

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}
variable {ι : Type} [Fintype ι]

def cone_measure_def (S : zeta_measure_structure D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0)
    (φ : ℕ → ℝ → ℝ≥0) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) : linear_recurrence_and_polynomial_bounds p W.M :=
  span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) (fun q : ℕ × ι => γ q.1 q.2 • cone_normalized_average S n N' (U q.2) q.1 E₁ E₂) ⊞₂
    martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))

def cone_weighted_sum_def (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => ∑ i, γ m i * combined_subspace (U i) μ

def cone_cumulative_sum_def (n : ℕ) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => φ j μ + ∑ m ∈ (Finset.range n).filter (j < ·), cone_weighted_sum_def U γ m μ


private theorem cone_measure_orthogonality_bound {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) {U U' : Set ℝ} (hU : MeasurableSet U) (hU' : MeasurableSet U') (hUI : U ⊆ open_interval_one_to_p p)
    (h_support_subset_2 : U' ⊆ open_interval_one_to_p p) {m m' : ℕ} (hm : m < n) (hm' : m' < n) (kernel_nonzero_2 : m ≠ m' ∨ inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U') = 0)
    (s : OnePoint (ZMod p)) :
    inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N'.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s)
                        (cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U' m' (N'.card : ℝ≥0)⁻¹) (cone_split_remainder U' m' (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      inner_product_form (cone_normalized_average S n N' U m E₁ E₂) (cone_normalized_average S n N' U' m' E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with set_eps
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_one_le_pow_2 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_nonneg_ratio_5 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [set_eps, NNReal.coe_inv, NNReal.coe_natCast]
  have h_eps_cubed_le_eps : (ε : ℝ) ≤ 3⁻¹ := by rw [h_nonneg_ratio_5]; exact inv_anti₀ (by norm_num) h_one_le_pow_2
  have epsilon_minus_one_mem : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_witt_vector_def : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right epsilon_minus_one_mem]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have hle : ∀ (V : Set ℝ) (j : ℕ), ∀ i, ∀ μ ∈ open_interval_one_to_p p, truncate_at_j j (combined_subspace V) i μ ≤ truncate_at_j (j + 1) (combined_subspace V) i μ := by
    intro V j i μ _
    unfold truncate_at_j
    split_ifs <;> first | omega | simp
  have h_lin_indep_2 := step_function_approximation.cone_unit_satisfies hU hUI (show m + 1 ≤ n by omega)
  have bilinear_form_action_on_e_j := step_function_approximation.cone_unit_satisfies hU hUI hm.le
  have cone_condition := step_function_approximation.cone_unit_satisfies hU' h_support_subset_2 (show m' + 1 ≤ n by omega)
  have h_coeff_in_closure := step_function_approximation.cone_unit_satisfies hU' h_support_subset_2 hm'.le
  rw [cross_entropy_additivity_same_point S (admissible_approximation hU hUI hm) (admissible_approximation hU' h_support_subset_2 hm') (admissible_refined_approximation hU hUI hm epsilon_minus_one_mem)
    (admissible_refined_approximation hU' h_support_subset_2 hm' epsilon_minus_one_mem) (fun i μ _ => refined_approx_le_approx h_witt_vector_def i μ)
    (fun i μ _ => refined_approx_le_approx h_witt_vector_def i μ) hE s]
  simp only [cone_normalized_average]
  rw [smul_invariant_dist]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cone_sum_distance_inequality N' _ _) (by positivity))
  rw [double_sum_diagonal_off_diagonal N' _ (cross_sum_p_adic p n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j (m' + 1) (combined_subspace U')) +
      cross_sum_p_adic p n (truncate_at_j m (combined_subspace U)) (truncate_at_j m' (combined_subspace U')))
    (cross_sum_p_adic p n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m' (combined_subspace U')) + cross_sum_p_adic p n (truncate_at_j m (combined_subspace U)) (truncate_at_j (m' + 1) (combined_subspace U')))
    (fun v _ => cross_entropy_additivity_same_point S h_lin_indep_2 cone_condition bilinear_form_action_on_e_j h_coeff_in_closure (hle U m) (hle U' m') hE v)
    (fun v _ w _ hvw => cross_entropy_additivity_distinct_points S h_lin_indep_2 cone_condition bilinear_form_action_on_e_j h_coeff_in_closure (hle U m) (hle U' m') hE hvw)]
  simp only [smooth_cutoff_one_minus_eps, smooth_cutoff_eps, truncation_as_scalar_indicator, bilinear_form_sum_scalar_family, closure_of_indicator hUI, closure_of_indicator h_support_subset_2]
  rcases kernel_nonzero_2 with kernel_nonzero_2 | hP
  · have hs : (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then 1 - ε else 0 : ℝ≥0) : ℝ)) +
        (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then ε else 0 : ℝ≥0) : ℝ)) =
        (ε : ℝ) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) +
        (1 - ε) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub epsilon_minus_one_mem, NNReal.coe_one, NNReal.coe_zero]); ring)
    have key : ∀ A B : ℝ, (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (K * A + K * (K - 1) * B) = (K : ℝ)⁻¹ * A + (1 - (K : ℝ)⁻¹) * B := by
      intro A B
      field_simp
    rw [h_nonneg_ratio_5] at hs ⊢
    rw [key]
    apply le_of_eq
    linear_combination (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U')) * hs
  · rw [hP]
    simp

private theorem cone_measure_approximation_bound (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : decreasing_truncated_sequence_prop n φ) (s : OnePoint (ZMod p)) :
    inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ s) (cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N'.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) (cone_normalized_average S n N' U m E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with set_eps
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_one_le_pow_2 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_nonneg_ratio_5 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [set_eps, NNReal.coe_inv, NNReal.coe_natCast]
  have h_eps_cubed_le_eps : (ε : ℝ) ≤ 3⁻¹ := by rw [h_nonneg_ratio_5]; exact inv_anti₀ (by norm_num) h_one_le_pow_2
  have epsilon_minus_one_mem : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_witt_vector_def : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right epsilon_minus_one_mem]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have h_lin_indep_2 := step_function_approximation.cone_unit_satisfies hU hUI (show m + 1 ≤ n by omega)
  have bilinear_form_action_on_e_j := step_function_approximation.cone_unit_satisfies hU hUI hm.le
  have hle : ∀ i, ∀ μ ∈ open_interval_one_to_p p, truncate_at_j m (combined_subspace U) i μ ≤ truncate_at_j (m + 1) (combined_subspace U) i μ := by
    intro i μ _
    unfold truncate_at_j
    split_ifs <;> first | omega | simp
  refine le_trans (le_of_eq ?_) (cone_sum_bound_by_norm S hW hU hUI hm hk hE _)
  have hsum : ∀ w ∈ N', inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))
      (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w) =
        cross_sum_p_adic p n φ (truncate_at_j (m + 1) (combined_subspace U)) + cross_sum_p_adic p n φ (truncate_at_j m (combined_subspace U)) := by
    intro w _
    rw [← cone_image_diagonal_constancy S hφ hE w]
    exact cross_entropy_additivity_same_point S hφ h_lin_indep_2 hφ bilinear_form_action_on_e_j (fun _ _ _ => le_rfl) hle hE w
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hK0.ne',
    cross_entropy_additivity_same_point S hφ (admissible_approximation hU hUI hm) hφ (admissible_refined_approximation hU hUI hm epsilon_minus_one_mem) (fun _ _ _ => le_rfl)
      (fun i μ _ => refined_approx_le_approx h_witt_vector_def i μ) hE s]
  simp only [smooth_cutoff_one_minus_eps, smooth_cutoff_eps, truncation_as_scalar_indicator, bilinear_form_mixed_family, closure_of_indicator hUI]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub epsilon_minus_one_mem, NNReal.coe_one, NNReal.coe_zero]) <;> ring)

omit [Fact p.Prime] in
private theorem cone_sum_split_at_index (j : ℕ) (τ : ℕ → ℝ≥0) (hτ : n ≤ j → τ j = 0) (c : ℝ≥0) :
    ∑ m ∈ Finset.range n, (if j < m then τ m else if j = m then c * τ m else 0) =
      ∑ m ∈ (Finset.range n).filter (j < ·), τ m + c * τ j := by
  classical
  rw [Finset.sum_ite, Finset.sum_ite_eq]
  congr 1
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, hτ (by omega)]

omit [Fact p.Prime] in
private theorem cone_cover_decomposition_with_subtraction {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) {ε : ℝ≥0} (hε : ε ≤ 1) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • cone_split_complement (U q.2) q.1 ε) + φ =
      fun m μ => cone_cumulative_sum_def n U γ φ m μ + cone_weighted_sum_def U γ m μ - ε * cone_weighted_sum_def U γ m μ := by
  funext j μ
  have hτ : n ≤ j → cone_weighted_sum_def U γ j μ = 0 := fun h => by simp [cone_weighted_sum_def, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * cone_split_complement (U i) m ε j μ =
      if j < m then cone_weighted_sum_def U γ m μ else if j = m then (1 - ε) * cone_weighted_sum_def U γ m μ else 0 := by
    intro m
    unfold cone_split_complement cone_weighted_sum_def
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [cone_sum_split_at_index j _ hτ, tsub_mul, one_mul]
  simp only [cone_cumulative_sum_def]
  rw [add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hε)]
  ring

omit [Fact p.Prime] in
private theorem cone_cover_decomposition_with_addition {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) (ε : ℝ≥0) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • cone_split_remainder (U q.2) q.1 ε) + φ =
      fun m μ => cone_cumulative_sum_def n U γ φ m μ + ε * cone_weighted_sum_def U γ m μ := by
  funext j μ
  have hτ : n ≤ j → cone_weighted_sum_def U γ j μ = 0 := fun h => by simp [cone_weighted_sum_def, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * cone_split_remainder (U i) m ε j μ =
      if j < m then cone_weighted_sum_def U γ m μ else if j = m then ε * cone_weighted_sum_def U γ m μ else 0 := by
    intro m
    unfold cone_split_remainder cone_weighted_sum_def
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [cone_sum_split_at_index j _ hτ]
  simp only [cone_cumulative_sum_def]
  ring

theorem cone_main_existence_and_bound (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    {U : ι → Set ℝ} (h_chi_mul : ∀ i, MeasurableSet (U i)) (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U))
    (hUI : ∀ i, U i ⊆ open_interval_one_to_p p) (γ : ℕ → ι → ℝ≥0) (hγ : ∀ m, n ≤ m → γ m = 0) {φ : ℕ → ℝ → ℝ≥0} (hφ : decreasing_truncated_sequence_prop n φ) :
    (cone_measure_def S n N' U γ φ E₁ E₂).martingale_integrable ∧ (∀ s', stabilizer_of_coloring (shifted_pair E₁ E₂) ((cone_measure_def S n N' U γ φ E₁ E₂).support_pair s')) ∧
      (∀ s : OnePoint (ZMod p), (cone_measure_def S n N' U γ φ E₁ E₂).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) =
        cone_construction_cone_evaluation_decomposition_2 S n (fun m μ => cone_cumulative_sum_def n U γ φ m μ + cone_weighted_sum_def U γ m μ - (N'.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U γ m μ)
          (fun m μ => cone_cumulative_sum_def n U γ φ m μ + (N'.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U γ m μ) E₁ E₂ s) ∧
      ∀ (N : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (z : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F),
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * martingale_type_via_monotone_linear_growth.divisibility_relation N z (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂)) +
            martingale_type_via_monotone_linear_growth.divisibility_relation N z (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) ≤
          martingale_type_via_monotone_linear_growth.divisibility_relation N z (cone_measure_def S n N' U γ φ E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with set_eps
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_one_le_pow_2 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_nonneg_ratio_5 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [set_eps, NNReal.coe_inv, NNReal.coe_natCast]
  have h_eps_cubed_le_eps : (ε : ℝ) ≤ 3⁻¹ := by rw [h_nonneg_ratio_5]; exact inv_anti₀ (by norm_num) h_one_le_pow_2
  have epsilon_minus_one_mem : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_witt_vector_def : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right epsilon_minus_one_mem]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ × ι → linear_recurrence_and_polynomial_bounds p W.M, ξ = fun q => γ q.1 q.2 • cone_normalized_average S n N' (U q.2) q.1 E₁ E₂ :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : linear_recurrence_and_polynomial_bounds p W.M,
      c₀ = martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := ⟨_, rfl⟩
  have xi_in_variety : ∀ q, ξ q = γ q.1 q.2 • cone_normalized_average S n N' (U q.2) q.1 E₁ E₂ := fun q => by rw [hξ]
  have hsum : cone_measure_def S n N' U γ φ E₁ E₂ = span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
    rw [hξ, hc₀]
    rfl
  have h_m_ne_zero_2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).martingale_integrable := fun q hq => by
    rw [xi_in_variety]
    exact (cone_measurable_set_property S hW (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq) hk hE).smul _
  have h_martingale_integrable : c₀.martingale_integrable := by
    rw [hc₀]
    exact adelic_transcendence_setup.module_element_is_in_span _
  have h_b_finite : (span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ).martingale_integrable := (cone_finset_sum_integral_bound _ ξ hfin ∅ fun _ => 0).1
  refine ⟨hsum ▸ h_b_finite.box h_martingale_integrable, ?_, ?_, ?_⟩
  · intro s' g hg
    have alg_hom_result : ∀ y : W.M.F, finite_strict_complete_distance.lift_filter_from_submodule (W.act.hom g) (W.log_bound_invariant g Unit) y = g • y := fun y => rfl
    have h_separation_2 : martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) (span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀) =
        span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
      rw [hom_preserves_binary_op, hom_preserves_convex_combination]
      congr 1
      · refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun q hq => ?_
        rw [xi_in_variety, cone_normalized_average, cone_element_from_finset, hom_preserves_smul, hom_preserves_smul, ← functoriality_under_hom]
        have hz : (fun v => finite_strict_complete_distance.lift_filter_from_submodule (W.act.hom g) (W.log_bound_invariant g Unit)
            (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (q.1 + 1) (combined_subspace (U q.2))) (truncate_at_j q.1 (combined_subspace (U q.2))) E₁ E₂
              (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))) =
            fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (q.1 + 1) (combined_subspace (U q.2))) (truncate_at_j q.1 (combined_subspace (U q.2))) E₁ E₂
              (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) := by
          funext v
          rw [alg_hom_result]
          exact cone_integral_insert_and_membership.stabilizer_of_coloring.cone_combined_membership S (step_function_approximation.cone_unit_satisfies (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq))
            (step_function_approximation.cone_unit_satisfies (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq).le) hE _ g hg
        rw [hz]
      · refine martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun t => ?_
        rw [martingale_type_via_monotone_linear_growth.hom_app_unit, hc₀, martingale_type_via_monotone_linear_growth.principal_projection_identity, alg_hom_result]
        exact cone_integral_insert_and_membership.stabilizer_of_coloring.cone_combined_membership S hφ hφ hE _ g hg
    rw [hsum]
    calc g • (span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).support_pair s' =
        finite_strict_complete_distance.lift_filter_from_submodule (W.act.hom g) (W.log_bound_invariant g Unit) ((span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).support_pair s') :=
          (alg_hom_result _).symm
      _ = (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) (span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀)).support_pair s' :=
          (martingale_type_via_monotone_linear_growth.hom_app_unit _ _ _ _).symm
      _ = (span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).support_pair s' := by rw [h_separation_2]
  · intro s
    obtain ⟨ℒ, convex_set_exists, hmem⟩ := exists_convex_set_containing_brackets S hE s
    have theta_in_nonunits : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), decreasing_truncated_sequence_prop n (cone_split_complement (U q.2) q.1 ε) :=
      fun q hq => admissible_approximation (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq)
    have h_one_le_prod_2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), decreasing_truncated_sequence_prop n (cone_split_remainder (U q.2) q.1 ε) :=
      fun q hq => admissible_refined_approximation (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq) epsilon_minus_one_mem
    have hfq : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) =
        γ q.1 q.2 • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement (U q.2) q.1 ε) (cone_split_remainder (U q.2) q.1 ε) E₁ E₂ s := by
      intro q hq
      rw [xi_in_variety, martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, cone_eval_at_point_eq S hW (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq) hk hE s]
    have h_adic_mem : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        γ q.1 q.2 • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement (U q.2) q.1 ε) (cone_split_remainder (U q.2) q.1 ε) E₁ E₂ s ∈ ℒ :=
      fun q hq => convex_set_exists.smul _ _ (hmem _ _ (theta_in_nonunits q hq) (h_one_le_prod_2 q hq))
    have hB : (span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) =
        span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) fun q =>
          γ q.1 q.2 • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement (U q.2) q.1 ε) (cone_split_remainder (U q.2) q.1 ε) E₁ E₂ s := by
      rw [cone_finset_sum_valuation_eq _ ξ _ ⟨ℒ, convex_set_exists, fun q hq => (hfq q hq).symm ▸ h_adic_mem q hq⟩ ?_]
      · exact convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions hfq
      · intro q hq q' hq' kernel_nonzero_2
        rw [hfq q hq, hfq q' hq', xi_in_variety, xi_in_variety, smul_invariant_dist, smul_invariant_dist]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine cone_measure_orthogonality_bound S hk hE (h_chi_mul q.2) (h_chi_mul q'.2) (hUI q.2) (hUI q'.2) (h_m_ne_zero_2 q hq) (h_m_ne_zero_2 q' hq') ?_ s
        by_cases hmm : q.1 = q'.1
        · exact Or.inr (bilinear_form_disjoint_sets_zero (pairwise_disjoint_x fun h => kernel_nonzero_2 (Prod.ext hmm h)))
        · exact Or.inl hmm
    have hr : c₀.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) = cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ s := by
      rw [hc₀, martingale_type_via_monotone_linear_growth.principal_projection_identity, cone_image_diagonal_constancy S hφ hE s]
    have h_nilpotent_3 : inner_product_form ((span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s))
        (c₀.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)) ≤ inner_product_form (span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ) c₀ := by
      rw [hB, hr, inner_symm_normed_cone_structure, convex_finset_sum_and_digit_independence.pairing_with_sum convex_set_exists (hmem _ _ hφ hφ) h_adic_mem,
        inner_symm_normed_cone_structure (span_of_finset_pairwise (Finset.range n ×ˢ Finset.univ) ξ) c₀]
      refine le_trans (Finset.sum_le_sum fun q hq => ?_) (norm_finset_sum_lower_bound c₀ _ ξ)
      rw [xi_in_variety, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, hc₀]
      exact mul_le_mul_of_nonneg_left (cone_measure_approximation_bound S hW hk hE (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq) hφ s)
        (by positivity)
    rw [hsum, martingale_type_via_monotone_linear_growth.map_add_under_bound _ _ _ h_nilpotent_3, hB, hr, bracket_finset_sum_distributivity S hE s _ _ _ _ theta_in_nonunits h_one_le_prod_2,
      ← cone_image_additivity S (cone_sum_admissible _ fun q hq => scalar_mul_preserves_bound (theta_in_nonunits q hq) _) hφ
        (cone_sum_admissible _ fun q hq => scalar_mul_preserves_bound (h_one_le_prod_2 q hq) _) hφ hE s,
      cone_cover_decomposition_with_subtraction hγ φ epsilon_minus_one_mem, cone_cover_decomposition_with_addition hγ φ]
  · intro N z
    have h1 := (cone_finset_sum_integral_bound _ ξ hfin N z).2
    have h2 := martingale_type_via_monotone_linear_growth.superadditive N z h_b_finite h_martingale_integrable
    have h3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), martingale_type_via_monotone_linear_growth.divisibility_relation N z (ξ q) =
        (γ q.1 q.2 : ℝ) * martingale_type_via_monotone_linear_growth.divisibility_relation N z (cone_normalized_average S n N' (U q.2) q.1 E₁ E₂) := fun q _ => by
      rw [xi_in_variety]
      exact martingale_type_via_monotone_linear_growth.energy_smul N z _ _
    rw [Finset.sum_congr rfl h3] at h1
    rw [hc₀] at h2
    rw [hsum, hc₀]
    linarith

end additive_combinatorics_sieve.Cone
