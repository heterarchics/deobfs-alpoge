module

public import Proofs.lwe_rounding_error
public import Proofs.empty_placeholder
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.sieve_gauss_sum_distance
public import Proofs.sieve_zeta_extension
public import Proofs.zmod_equidistribution
public import Proofs.crt_sieve_counting_bounds
public import Proofs.weighted_integral_sum_proximity
public import Proofs.surjection_cardinality_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem exists_enlarged_modulus {T : ℝ} (hT : 1 ≤ T) (Q : σ → ℕ) [∀ α, NeZero (Q α)] (k : ℕ) :
    ∃ Q' : σ → ℕ, (∀ α, NeZero (Q' α)) ∧ (∀ α, (Q α : ℝ) * T ^ k ≤ Q' α) ∧
      ∀ α, Real.log (Q' α) ≤ Real.log (Q α) + k * Real.log T + 1 := by
  have h1 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine ⟨fun α => ⌈(Q α : ℝ) * T ^ k⌉₊, fun α => ⟨?_⟩, fun α =>
    (spectral_character_approximation.weighted_integral_sum_proximity.ceil_power_log_bound (h1 α) hT k).1, fun α =>
    (spectral_character_approximation.weighted_integral_sum_proximity.ceil_power_log_bound (h1 α) hT k).2⟩
  have := (spectral_character_approximation.weighted_integral_sum_proximity.ceil_power_log_bound (h1 α) hT k).1
  have hp : (0 : ℝ) < ⌈(Q α : ℝ) * T ^ k⌉₊ :=
    lt_of_lt_of_le (mul_pos (by linarith [h1 α]) (by positivity)) this
  exact_mod_cast hp.ne'

private theorem coefficient_inequality_3_2_1 (hT : sieve_condition sc) : 3 * sieve_decay_power sc 1 + 2 * sieve_decay_power sc 3 ≤ sieve_decay_power sc 4 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  unfold sieve_decay_power
  have dot_product_expand : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h5 : (5 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have eval_sum_result : (5 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ (2 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (5 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
        _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * (2 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact eval_sum_result.trans (Real.rpow_le_rpow (by positivity) hT.1 (by norm_num))
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (2 / 81 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := by
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  rw [hsplit]
  have hp : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := Real.rpow_nonneg valuation_subring_integral.le _
  nlinarith

theorem truncation_preserves_distribution_property (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {θ : ℝ≥0} (hθ : θ ≤ 1) (h_siegel_exists : (sc.T)⁻¹ ≤ θ)
    (hp : ∀ α m μ, p α m μ ≤ 1) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (q' α) (fun m μ => p α m μ - θ), approximation_structure_zmod_equidistribution_main ζ)
    (h : lwe_rounding_error_bound sc p y lo U δ) :
    lwe_rounding_error_bound sc (fun α m μ => min (p α m μ) θ) (push_product_fst_snd θ q' y) lo (U - 10 * Real.log sc.T)
      (δ + sieve_decay_power sc 4) := by
  intro Q _ hQq h_one_le_gr lie_exp_nilpotent_decomposition
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_abs_norm : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]
    have := Real.exp_one_lt_d9
    linarith [sc.sc_T_lower_bound]
  have h_finrank_bound_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpos : ∀ (X : σ → ℕ) [∀ α, NeZero (X α)] (α : σ), (0 : ℝ) < X α := fun X _ α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have bound_monotone_exponent : ∀ (X X' : σ → ℕ) (k : ℕ), (∀ α, (X α : ℝ) * sc.T ^ k ≤ X' α) → ∀ α, (X α : ℝ) ≤ X' α :=
    fun X X' k h α => le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)) (h α)
  obtain ⟨Q₀, h_q0_surjective, h_surjective_divisible, h_surjective_4⟩ := exists_enlarged_modulus analytic_approx Q 4
  obtain ⟨Q₁, h_surj_result, surj_divisible, h_surj_divisible⟩ := exists_enlarged_modulus analytic_approx Q₀ 10
  obtain ⟨Q₂, h_q2_exists, surjective_witness_2, h_divisible⟩ := exists_enlarged_modulus analytic_approx Q₁ 10
  have h_mono_bound := bound_monotone_exponent _ _ _ h_surjective_divisible
  have h_exponent_bound := bound_monotone_exponent _ _ _ surj_divisible
  have exponent_mono_bound := bound_monotone_exponent _ _ _ surjective_witness_2
  have h_l_bound : ∀ α, Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => (h_one_le_gr α).2
  have log_q_le_u : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    push_cast at h_surjective_4; linarith [h_surjective_4 α, h_l_bound α]
  have h_log_upper : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    push_cast at h_surjective_4 h_surj_divisible h_divisible; linarith [h_surjective_4 α, h_surj_divisible α, h_divisible α, h_l_bound α]
  have h_log_q_le_u : ∀ α, Real.log (Q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₁ α) (exponent_mono_bound α)).trans (h_log_upper α)
  have h_log_q0_bound_2 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₀ α) (h_exponent_bound α)).trans (h_log_q_le_u α)
  have log_lower_bound_4 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_one_le_gr α).1.trans (Real.log_le_log (hpos Q α) (h_mono_bound α))
  have log_q1_lower_bound : ∀ α, lo ≤ Real.log (Q₁ α) := fun α =>
    (log_lower_bound_4 α).trans (Real.log_le_log (hpos Q₀ α) (h_exponent_bound α))
  have h_lo_le_log : ∀ α, lo ≤ Real.log (Q₂ α) := fun α =>
    (log_q1_lower_bound α).trans (Real.log_le_log (hpos Q₁ α) (exponent_mono_bound α))
  have h_q_times_t_pow_2 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (h_mono_bound α)
  have scaled_power_le_q : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₁ α := fun α => (h_q_times_t_pow_2 α).trans (h_exponent_bound α)
  have h_qt_pow_le_q : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => (scaled_power_le_q α).trans (exponent_mono_bound α)
  have pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_l_bound α]
  have h_log_bound : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_log_q0_bound_2 α]
  have h_log_bound_62 : ∀ α, Real.log (Q₁ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_log_q_le_u α]
  have h_q2_ne_q : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_log_upper α]
  have convergence_of_scaled_sums := hex Q hQq (fun α => ⟨(h_one_le_gr α).1, by linarith [h_l_bound α]⟩)
  have E₀ := hex Q₀ h_q_times_t_pow_2 (fun α => ⟨log_lower_bound_4 α, h_log_q0_bound_2 α⟩)
  have E₁ := hex Q₁ scaled_power_le_q (fun α => ⟨log_q1_lower_bound α, h_log_q_le_u α⟩)
  have E₂ := hex Q₂ h_qt_pow_le_q (fun α => ⟨h_lo_le_log α, h_log_upper α⟩)
  let approx_transform : ∀ α, w.field_sieve_data sc (Q₀ α) (p α) := fun α => Classical.choice (E₀ α).1
  let approx_cond_one_point_2 : ∀ α, w.field_sieve_data sc (Q₀ α) (fun m μ => min (p α m μ) θ) := fun α => Classical.choice (E₀ α).2.1
  choose ζ hζ using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (approx_transform α)
  choose h_cell_distance_bound_2 h_zeta_pow using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (approx_cond_one_point_2 α)
  choose h_seminorm_choice h_semi_norm using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (Classical.choice (E₀ α).2.2.1)
  choose h_shifted_approx_struct h_range_base using fun α => exists_zeta_with_given_properties hT (pair_second_component α) (Classical.choice (convergence_of_scaled_sums α).2.2.1)
  choose h_seminorm_extension chosen_seminorm using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (Classical.choice (E₀ α).2.2.2.1)
  choose h_choose_3 h_seminorm_witness using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (Classical.choice (E₀ α).2.2.2.2.1)
  choose h_seminorm_4 h_seminorm_bound using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (Classical.choice (E₀ α).2.2.2.2.2)
  have box_extension_bound := main_bound_finite_product h_siegel_exists hθ hT hσ ζ h_cell_distance_bound_2 h_shifted_approx_struct h_seminorm_choice (fun α => (hζ α).2) (fun α => (h_zeta_pow α).2)
    (fun α => (h_range_base α).2) (fun α => (h_semi_norm α).2) h_seminorm_extension h_choose_3 h_seminorm_4 (fun α => (chosen_seminorm α).2) (fun α => (h_seminorm_witness α).2)
    (fun α => (h_seminorm_bound α).2) h_surjective_divisible surj_divisible h_log_bound_62 (fun α => ⟨(E₁ α).1, (E₁ α).2.1, (E₁ α).2.2.1⟩)
    (fun α => ⟨(E₁ α).2.2.2.1, (E₁ α).2.2.2.2.1, (E₁ α).2.2.2.2.2⟩) Q₂ surjective_witness_2 h_q2_ne_q (fun α => (E₂ α).2.1)
  have h_eventually_homog : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) = approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_transform α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
    congr 1; funext α; exact (hζ α).1
  have em : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) = approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
    congr 1; funext α; exact (h_zeta_pow α).1
  rw [h_eventually_homog, em] at box_extension_bound
  have hST : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_bound α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T := hσ.trans h_finrank_bound_4
    have implies_chain_step : sc.T ≤ sc.T ^ 3 := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 3 := pow_le_pow_right₀ analytic_approx (by norm_num)
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
      rw [this]; nlinarith [sc.sc_T_lower_bound]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h_cov_2 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    (hq α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)) (hQq α))
  have q_times_t4_le_q : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (Nat.cast_nonneg _)) (hQq α)
  have hJ₀ := h Q₀ h_q_times_t_pow_2 (fun α => ⟨log_lower_bound_4 α, log_q_le_u α⟩) approx_transform
  have hle := spectral_character_approximation.surjection_cardinality_and_zmod_shift.transfer_le_bound hT hσ h_log_bound approx_transform y hST hτ1 hq h_cov_2 θ hJ₀
  have h_card_sum := le_approximate_triangle hle box_extension_bound
  have hb := spectral_character_approximation.crt_surjectivity_counting_bounds.sum_of_ratios_bound hT (M := (Fintype.card σ : ℝ)) (by positivity) hσ (by positivity) le_rfl
    valuation_subring_integral.le le_rfl
  have hA : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.chain_edge_lengths_positive])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hB : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * entropy_growth_bound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.chain_edge_lengths_positive])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have h₀ : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (push_product_fst_snd θ q' y)
      ((δ + sieve_decay_power sc 1 + 2 * sieve_decay_power sc 3) * √(Fintype.card σ)) := le_monotone_in_delta h_card_sum (by nlinarith)
  have hd := spectral_character_approximation.zmod_equidistribution_main.action_transfer_le_property hT hσ (push_product_fst_snd θ q' y) h_log_bound approx_cond_one_point_2 h₀ q_times_t4_le_q h_surjective_divisible lie_exp_nilpotent_decomposition
  refine le_monotone_in_delta hd ?_
  have := coefficient_inequality_3_2_1 hT
  have b_mem_m := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  nlinarith

end spectral_character_approximation.zmod_equidistribution_main
