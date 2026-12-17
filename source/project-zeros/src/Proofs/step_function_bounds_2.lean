module
public import Proofs.weight_sieve_construction
public import Proofs.frequency_window_major_arc
public import Proofs.character_sum_smooth_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace box_functional_squared_bounds

theorem support_finite_window {η : ℝ} {m : ℕ} {f : ℤ → ℕ} (hη : 0 < η) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (grid_function_type.exists_J_prime_halved f).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k a b hab
    show grid_function_type.exists_J_prime_halved f b k ≤ grid_function_type.exists_J_prime_halved f a k
    unfold grid_function_type.exists_J_prime_halved
    split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num
  · intro j k
    unfold grid_function_type.exists_J_prime_halved
    split_ifs <;> simp
  · intro j k hj
    have := hm k
    unfold grid_function_type.exists_J_prime_halved
    rw [if_neg (by omega)]
  · intro j k kernel_nonzero_2
    have hf : f k ≠ 0 := by
      intro h0
      apply kernel_nonzero_2
      simp [grid_function_type.exists_J_prime_halved, h0]
    obtain ⟨h1, h2⟩ := hs k hf
    have hk : (0 : ℝ) < k := by
      by_contra hc
      push_neg at hc
      have h_eta_identity : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.2 h_eta_identity
      linarith
    constructor
    · exact_mod_cast hk.le
    · unfold subexponential_matrix.log_threshold_exponent
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [← Real.log_exp (((k : ℝ) + 1) * η)]
        exact Real.log_le_log (Real.exp_pos _) h2
      have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      nlinarith

theorem zero_at_zero_step_function_cardinality_bounds {P : grid_function_type} {m : ℕ} {k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m 0 k₁) (η : ℝ) :
    P.iterative_join 0 η = fun _ _ => 0 := by
  funext j μ
  unfold grid_function_type.iterative_join
  split_ifs
  · simp only [div_zero, Real.log_zero, zero_div, Int.ceil_zero, zero_sub]
    by_contra kernel_nonzero_2
    have := (hP.2.2.2 j (-1) kernel_nonzero_2).1
    omega
  · rfl

theorem symmetry_step_function_cardinality_bounds (P : grid_function_type) (h η : ℝ) : P.iterative_join h η = P.iterative_join (-h) η := by
  funext j μ
  unfold grid_function_type.iterative_join
  split_ifs
  · rw [div_neg, Real.log_neg_eq_log]
  · rfl

theorem cardinality_bound_step_function_cardinality_bounds {P : grid_function_type} {m n : ℕ} {h η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 50)
    (hP : P.valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) : weighted_integral_sum_additive_combinatorics_sieve n (P.iterative_join h η) (P.iterative_join h η) ≤ m := by
  have pos : ∀ h' : ℝ, 0 < h' → weighted_integral_sum_additive_combinatorics_sieve n (P.iterative_join h' η) (P.iterative_join h' η) ≤ m := by
    intro h' hh'
    have hmono : weighted_integral_sum_additive_combinatorics_sieve n (P.iterative_join h' η) (P.iterative_join h' η) ≤
        weighted_integral_sum_additive_combinatorics_sieve (max n m) (P.iterative_join h' η) (P.iterative_join h' η) := by
      unfold weighted_integral_sum_additive_combinatorics_sieve
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n m)) fun j _ _ => ?_
      refine setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
      exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Set.mem_Ioi.1 hμ).le
    exact hmono.trans (smooth_number_character_sum_bounds.smooth_number_bound_smooth_number_character_sum_bounds hh' hη eta_le_one (le_max_right n m) hP)
  rcases lt_trichotomy h 0 with hn | h0 | hp
  · rw [symmetry_step_function_cardinality_bounds P h η]
    exact pos (-h) (neg_pos.2 hn)
  · subst h0
    rw [zero_at_zero_step_function_cardinality_bounds hP η]
    simp [weighted_integral_sum_additive_combinatorics_sieve]
  · exact pos h hp

theorem squared_sum_bound {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → grid_function_type} {m : ℕ} (hT : 1 ≤ sc.T) (hη : 0 < η) (eta_le_one : η ≤ 1 / 50)
    (ha : ∀ α, (a α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) (ζ : ∀ α, structure_with_cell_distance_bound w sc q ((a α).iterative_join h η))
    (hζ : ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) (X : product_finite_type → ∀ _ : σ, ZMod q) (hX : uniform_random_variable X) :
    norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (indep_pi_iff (E := fun α ω => X ω α)).1 hX
  have h_aux_6 : ∀ α, (ζ α).Y (fun o => X o α) ∈ zero_valued_set w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) ^ 2 = ∑ α, norm_from_origin ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact zmod_equidistribution_main.independence_norm_misc.prod_sum_2 hBc.2 h_aux_6 h_aux_6
  have analytic_approx : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have reindex_valuation : ∀ α, norm_from_origin ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).sq_norm_eq_integral_sq _ (hBc.1 α))).2
    have e2 := cardinality_bound_step_function_cardinality_bounds (n := sc.n) (h := h) hη eta_le_one (ha α)
    linarith
  rw [P]
  calc ∑ α, norm_from_origin ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => reindex_valuation α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end box_functional_squared_bounds

theorem st_y_bound {sc : sieve_parameter_context} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} {m : ℕ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 100) (hT : 1 ≤ sc.T)
    (hg : exponential_growth_condition η m g) (hε : 0 ≤ ε) (S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε lo U δ) :
    y_common_value S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card σ₀) := by
  have h_eta_le : η ≤ 1 / 50 := by linarith
  have ha : ∀ α, (grid_function_type.exists_J_prime_halved (g α)).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η) := fun α =>
    box_functional_squared_bounds.support_finite_window hη (fun k => hg.1 α k) (fun k => hg.2 α k)
  have hc : 0 ≤ Real.sqrt (Fintype.card σ₀) := Real.sqrt_nonneg _
  by_cases hX : ∃ X : product_finite_type → Box (fun _ : σ₀ => q), uniform_random_variable X
  · obtain ⟨X, hX⟩ := hX
    rw [y_common_value_witness _ X hX]
    have hn := S.st.Z_satisfies_relation X hX
    have hp := box_functional_squared_bounds.squared_sum_bound hT hη h_eta_le ha S.st.ζ S.st.good X hX
    have hp' : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (S.st.ζ α).toapproximation_data_field_sieve_construction).Y X) ≤
        Real.sqrt (m + 1) * Real.sqrt (Fintype.card σ₀) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hp)
    have partial_unit_update : norm_from_origin (S.st.y.Y X) ≤ dist (S.st.y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (S.st.ζ α).toapproximation_data_field_sieve_construction).Y X) +
        norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (S.st.ζ α).toapproximation_data_field_sieve_construction).Y X) := by
      unfold norm_from_origin
      exact dist_triangle _ _ _
    nlinarith
  · have h0 : y_common_value S.st.y = 0 := by
      unfold y_common_value
      rw [dif_neg hX]
    rw [h0]
    exact mul_nonneg (by positivity) hc

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
