module

public import Proofs.grid_weighted_sums
public import Proofs.step_function_evaluation
public import Proofs.cell_distance_bound
public import Proofs.product_equivariance_map
public import Proofs.zmod_sieve_equidistribution
public import Proofs.independence_norm_bounds
public import Proofs.frequency_window_major_arc
public import Proofs.bilinear_integral_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.smooth_number_character_sum_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem smooth_number_bound_smooth_number_character_sum_bounds {P : grid_function_type} {m n : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one : η ≤ 1 / 50)
    (hmn : m ≤ n) (hP : P.valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) : weighted_integral_sum_additive_combinatorics_sieve n (P.iterative_join h η) (P.iterative_join h η) ≤ m := by
  have pred_trace : weighted_integral_sum_additive_combinatorics_sieve n (P.iterative_join h η) (P.iterative_join h η) = weighted_integral_sum_additive_combinatorics_sieve m (P.iterative_join h η) (P.iterative_join h η) := by
    unfold weighted_integral_sum_additive_combinatorics_sieve
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, P.iterative_join h η j μ = 0 := by
      intro μ
      unfold grid_function_type.iterative_join
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [pred_trace]
  let g : additive_combinatorics_sieve.Parameters := ⟨h, η, (subexponential_matrix.log_threshold_exponent η).toNat, hh, hη, eta_le_one⟩
  have measurable_precomp : g.consistent_weighting (P.iterative_join h η) := grid_function_type.evaluation_bound_under_condition hP g le_rfl (Int.self_le_toNat _)
  have h1 : ∀ j μ, P.iterative_join h η j μ ≤ 1 := by
    intro j μ
    unfold grid_function_type.iterative_join
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  have hmeas := (grid_function_type.S_is hP h η).1
  refine (bilinear_form_bound_additive_combinatorics_sieve_3 measurable_precomp h1 hmeas).trans ?_
  have h0 : 0 ≤ Real.log 1.8 / η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
  have hK : ((subexponential_matrix.log_threshold_exponent η).toNat : ℝ) < Real.log 1.8 / η + 1 := by
    unfold subexponential_matrix.log_threshold_exponent
    rw [Int.ceil_toNat]
    exact Nat.ceil_lt_add_one h0
  have hl : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have k_eta_bound_2 : ((subexponential_matrix.log_threshold_exponent η).toNat : ℝ) * η ≤ 1 := by
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by
      field_simp
    have := mul_lt_mul_of_pos_right hK hη
    rw [e1] at this
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  show (m : ℝ) * (((subexponential_matrix.log_threshold_exponent η).toNat : ℝ) * η) ≤ m
  nlinarith

theorem character_sum_squared_bound {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → grid_function_type} {m : ℕ} (hT : 1 ≤ sc.T) (hh : 0 < h) (hη : 0 < η) (eta_le_one : η ≤ 1 / 50) (hmn : m ≤ sc.n)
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
    have e2 := smooth_number_bound_smooth_number_character_sum_bounds (n := sc.n) hh hη eta_le_one hmn (ha α)
    linarith
  rw [P]
  calc ∑ α, norm_from_origin ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => reindex_valuation α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end spectral_character_approximation.sieve_construction_estimates.smooth_number_character_sum_bounds
