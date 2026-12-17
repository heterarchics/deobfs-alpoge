module

public import Proofs.exponential_interval_sieve
public import Proofs.sieve_filter_bounds
public import Proofs.norm_locality_cone
public import Proofs.weighted_integral_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.sieve_functional_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem filter_function_equality (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) :
    sieve_filter_construction.filter_union_over_range g i₀ kl uniform_zero_bound = spectral_character_approximation.Filter.filter_union_over_range g i₀ kl uniform_zero_bound := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.h_eta_pos_4.le)) g.beta_pos_x.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + uniform_zero_bound)
  unfold sieve_filter_construction.filter_union_over_range spectral_character_approximation.Filter.filter_union_over_range
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, Parameters.pairing_map, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

private theorem linear_combination_filter_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {F M : ℝ} (Y : ∀ α, approximation_data_field_sieve_construction w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hY : ∀ α (Z : product_finite_type → Γ α), uniform_random_variable Z → norm_from_origin ((Y α).Y Z) ≤ F) (X : product_finite_type → ∀ α, Γ α) (hX : uniform_random_variable X) :
    norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (c α) (Y α)).Y X) ≤ Fintype.card σ * (M * F) := by
  show norm_from_origin (span_of_finset_pairwise Finset.univ fun α => (c α) • (Y α).Y fun o => X o α) ≤ _
  refine (spectral_character_approximation.norm_locality_cone_indicator.norm_of_sum_triangle_inequality _ _).trans ?_
  have proper_analytic_action_4 := ((indep_pi_iff (E := fun α o => X o α)).mp hX).1
  calc ∑ α, norm_from_origin (c α • (Y α).Y fun o => X o α) ≤ ∑ _α : σ, M * F := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [norm_smul_nnreal]
        exact mul_le_mul (hc α) (hY α _ (proper_analytic_action_4 α)) (norm_nonneg_normed_cone_structure_3 _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * F) := by simp

private theorem nat_sub_cast_le (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private theorem multi_filter_bound {sc : sieve_parameter_context} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.field_sieve_data sc (Q i) a) {F : ℝ}
    (left_kernel_of_one_minus_eps : ∀ i (Z : product_finite_type → ZMod (Q i)), uniform_random_variable Z → norm_from_origin ((J i).Y Z) ≤ F) (v : option_int_type)
    (X : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (hX : uniform_random_variable X) :
    norm_from_origin ((filter_construction_from_bijective (κ := κ) J v).Y X) ≤ (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (m * F) := by
  cases v with
  | some b =>
    exact linear_combination_filter_bound (fun α : is_norm_on_R2 κ m => (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => nat_sub_cast_le m α.2) (fun α Z one_point_weighted_sum_probabilistic_independence_bounds => left_kernel_of_one_minus_eps α.2 Z one_point_weighted_sum_probabilistic_independence_bounds) (fun o => zmod_polynomial_update b (X o))
      (matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_implies_surjective_on_fintype (zmod_polynomial_update_bijective b)) X hX)
  | none =>
    exact linear_combination_filter_bound (fun α : is_norm_on_R2 κ m => (J (Fin.rev α.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => nat_sub_cast_le m α.2)
      (fun α Z one_point_weighted_sum_probabilistic_independence_bounds => left_kernel_of_one_minus_eps (Fin.rev α.2) Z one_point_weighted_sum_probabilistic_independence_bounds) (fun o => zmod_tuple_reverse_index (X o))
      (matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_implies_surjective_on_fintype bijective_index_reversal) X hX)

private theorem single_modulus_functional_bound {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : zmod_equidistribution_main.sieve_condition sc)
    (J : w.field_sieve_data sc q a) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    norm_from_origin (J.Y X) ^ 2 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n a a + 100 := by
  have h := main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w J hX
  obtain ⟨analytic_approx, -, he⟩ := hT
  have h_t_pos_2 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) analytic_approx
  have not_in_t1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) analytic_approx
  have he1 : sc.e ≤ sc.T⁻¹ := by
    refine he.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le not_in_t1 (by norm_num)
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by
    calc sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right he1 h_t_pos_2.le
      _ = 1 := inv_mul_cancel₀ h_t_pos_2.ne'
  have h2 := (abs_le.mp h).2
  nlinarith

theorem main_sieve_bound_sieve_functional_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc sc' : sieve_parameter_context} {g : Parameters} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl uniform_zero_bound : ℕ} (hS : lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound) (hT' : zmod_equidistribution_main.sieve_condition sc') (hn : sc'.n = m)
    (hϖ : (40 : ℝ) ≤ ϖ) (R' : ℕ) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.field_sieve_data sc' (Q' i) (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))))
    (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q') (hB : uniform_random_variable B) :
    norm_from_origin ((sieve_construction (κ := κ) ϖ R' K).Y B) ≤ Θ ^ 6 := by
  have hΘ := hS.hundred_le_Theta
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have v_positive : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
  have gram_det_result : weighted_integral_sum_additive_combinatorics_sieve sc'.n (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0)))
      (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))) ≤ Θ * Θ := by
    have h := spectral_character_approximation.norm_locality_cone_indicator.cone_indicator_cardinality_bound (g := g) (m := sc'.n) (n := sc'.n) (i₀ := i₀) le_rfl hS.span_bound_via_scaled_vectors
      hS.ε_pos hS.epsilon_upper_bound_one_over_hundred hS.lattice_param_eq hS.perm_commutes_with_indexing
    rw [filter_function_equality] at h
    refine h.trans ?_
    rw [hn]
    exact mul_le_mul hm hS.approx_weighted_bound (inv_nonneg.mpr hS.ε_pos.le) h_cast_nonneg_4
  have hK : ∀ i (Z : product_finite_type → ZMod (Q' i)), uniform_random_variable Z → norm_from_origin ((K i).Y Z) ≤ 2 * Θ := by
    intro i Z one_point_weighted_sum_probabilistic_independence_bounds
    have h := single_modulus_functional_bound hT' (K i) one_point_weighted_sum_probabilistic_independence_bounds
    have h0 := norm_nonneg_normed_cone_structure_3 ((K i).Y Z)
    nlinarith
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    simp only [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have hH : ∀ v (X : product_finite_type → ultrametric_germ_davenport (κ := κ) Q'), uniform_random_variable X → norm_from_origin ((filter_construction_from_bijective (κ := κ) K v).Y X) ≤ 4 * Θ ^ 4 := by
    intro v X hX
    refine (multi_filter_bound K hK v X hX).trans ?_
    have h1 : (m : ℝ) * (2 * Θ) ≤ Θ * (2 * Θ) := mul_le_mul_of_nonneg_right hm (by linarith)
    calc (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (m * (2 * Θ)) ≤ (2 * Θ ^ 2) * (Θ * (2 * Θ)) :=
          mul_le_mul hcard h1 (by positivity) (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hC := spectral_character_approximation.norm_locality_cone_indicator.approximation_error_bound_norm_locality_cone_indicator v_positive R' (fun v => filter_construction_from_bijective (κ := κ) K v) hH B hB
  have h_k_g_snd : norm_from_origin ((sieve_construction (κ := κ) ϖ R' K).Y B) ≤ norm_from_origin ((scaled_combination_filter ϖ R' fun v => filter_construction_from_bijective (κ := κ) K v).Y B) :=
    spectral_character_approximation.norm_locality_cone_indicator.scaling_reduces_norm _ hB.1 ((scaled_combination_filter ϖ R' fun v => filter_construction_from_bijective (κ := κ) K v).fix B hB)
  have h_sq_le_pow4 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
    rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
    linarith
  have theta_pow_four_pos : 1 ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
  have reduction_coordinate_height_dichotomy : Θ ^ 6 = Θ ^ 2 * Θ ^ 4 := by ring
  have mf_height_exponent_bound : 10000 ≤ Θ ^ 2 := by nlinarith
  have h7 : 10000 * Θ ^ 4 ≤ Θ ^ 2 * Θ ^ 4 := mul_le_mul_of_nonneg_right mf_height_exponent_bound (by linarith)
  linarith

end spectral_character_approximation.Filter.sieve_functional_bounds
