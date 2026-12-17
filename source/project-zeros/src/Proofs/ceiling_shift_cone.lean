module

public import Proofs.lattice_encoding_bounds
public import Proofs.coefficient_lattice_bounds
public import Proofs.weight_profile_sieve
public import Proofs.upper_bound_rat_estimate
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.approximation_transfer
public import Proofs.zmod_equidistribution_projection
public import Proofs.independent_product_pairing
public import Proofs.sieved_vector_bounds
public import Proofs.step_function_evaluation
public import Proofs.bilinear_integral_bound


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.iterative_approximation_estimates.ceiling_shift_cone_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

private theorem private_bound_log_two_over_eta {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) (kl i : ℕ) :
    (spectral_character_approximation.sieve_construction_estimates.op_a m η (-(kl : ℤ)) i).valid_encoding_structure_conditional_midpoint_protocol m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := by
  have hr0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hE : (0 : ℤ) ≤ ⌈Real.log 2 / η⌉ :=
    Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [spectral_character_approximation.sieve_construction_estimates.op_a, spectral_character_approximation.sieve_construction_estimates.linear_decay_profile]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [spectral_character_approximation.sieve_construction_estimates.op_a, spectral_character_approximation.sieve_construction_estimates.linear_decay_profile]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have iterated_ratio_eq_g : (m : ℝ) ≤ j := by exact_mod_cast hj
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [spectral_character_approximation.sieve_construction_estimates.op_a, spectral_character_approximation.sieve_construction_estimates.linear_decay_profile]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [spectral_character_approximation.sieve_construction_estimates.op_a] at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 with h1 h2
    all_goals first
      | exact absurd rfl kernel_nonzero_2
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

private theorem shift_preserves_property_ceiling_shift_cone_bounds {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (s : ℤ) :
    (P.shift s).valid_encoding_structure_conditional_midpoint_protocol m (k₀ + s) (k₁ + s) := by
  refine ⟨fun k => hP.1 (k - s), fun j k => hP.2.1 j (k - s), fun j k hj => hP.2.2.1 j (k - s) hj,
    fun j k kernel_nonzero_2 => ?_⟩
  have := hP.2.2.2 j (k - s) kernel_nonzero_2
  constructor <;> omega

private theorem ceiling_sum_bound {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl uniform_zero_bound : ℕ}
    (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / η⌉₊) (exists_compatible_beta : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ((kl + uniform_zero_bound : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
  have h2 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have hl : 0 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.2 (Real.log_nonpos hε.le (by linarith))
  have he : 0 ≤ Real.log ε⁻¹ / η := div_nonneg hl hη.le
  have c1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by rw [exists_compatible_beta]; exact Nat.ceil_lt_add_one he
  have c2 : (uniform_zero_bound : ℝ) < Real.log 2 / η + 1 := by rw [h_coeff_integrality]; exact Nat.ceil_lt_add_one h2
  have d1 := mul_lt_mul_of_pos_right c1 hη
  have d2 := mul_lt_mul_of_pos_right c2 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at d1 d2
  push_cast
  rw [add_mul]
  linarith

theorem cone_element_properties_ceiling_shift_cone_bounds {h η ε : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    {m kl uniform_zero_bound : ℕ} (hm : 1 ≤ m) (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / η⌉₊) (exists_compatible_beta : kl = ⌈Real.log ε⁻¹ / η⌉₊) (i : ℕ) :
    (make_decay_params h η hh hη eta_bound kl uniform_zero_bound).consistent_weighting ((op_a m η (-(kl : ℤ)) i).iterative_join h η) ∧
      additive_combinatorics_sieve.decreasing_truncated_sequence_prop m ((op_a m η (-(kl : ℤ)) i).iterative_join h η) ∧
      (∀ j μ, (op_a m η (-(kl : ℤ)) i).iterative_join h η j μ ≤ 1) ∧
      ∀ n : ℕ, m ≤ n → weighted_integral_sum_additive_combinatorics_sieve n ((op_a m η (-(kl : ℤ)) i).iterative_join h η) ((op_a m η (-(kl : ℤ)) i).iterative_join h η) ≤
        m * (Real.log ε⁻¹ + 2) := by
  have hP : (op_a m η (-(kl : ℤ)) i).valid_encoding_structure_conditional_midpoint_protocol m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := private_bound_log_two_over_eta hm hη kl i
  have h0 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have log_ceil_eq : (⌈Real.log 2 / η⌉ : ℤ) = (uniform_zero_bound : ℤ) := by
    rw [h_coeff_integrality]
    first
      | exact (Int.natCast_ceil_eq_ceil h0).symm
      | exact (Nat.h_nat_eq h0).symm
  have hβ : (0 : ℝ) < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have hst : (op_a m η (-(kl : ℤ)) i).iterative_join h η =
      ((op_a m η (-(kl : ℤ)) i).shift (kl : ℤ)).iterative_join (h * Real.exp (-(kl * η))) η := by
    rw [← grid_function_type.evaluation_shift_commutes _ hβ hη (kl : ℤ)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    have e0 : -((kl : ℝ) * η) + (((kl : ℤ) : ℝ)) * η = 0 := by push_cast; ring
    rw [e0, Real.exp_zero, mul_one]
  have h_approx_cond_14 := shift_preserves_property_ceiling_shift_cone_bounds hP (kl : ℤ)
  have measurable_precomp : (make_decay_params h η hh hη eta_bound kl uniform_zero_bound).consistent_weighting ((op_a m η (-(kl : ℤ)) i).iterative_join h η) := by
    rw [hst]
    refine grid_function_type.evaluation_bound_under_condition h_approx_cond_14 (make_decay_params h η hh hη eta_bound kl uniform_zero_bound) (by omega) ?_
    show ⌈Real.log 2 / η⌉ + (kl : ℤ) ≤ ((kl + uniform_zero_bound : ℕ) : ℤ)
    rw [log_ceil_eq]
    push_cast
    omega
  have hIs := grid_function_type.S_is hP h η
  have h1 : ∀ j μ, (op_a m η (-(kl : ℤ)) i).iterative_join h η j μ ≤ 1 := by
    intro j μ
    unfold grid_function_type.iterative_join
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨measurable_precomp, hIs, h1, fun n hn => ?_⟩
  have pred_trace : weighted_integral_sum_additive_combinatorics_sieve n ((op_a m η (-(kl : ℤ)) i).iterative_join h η) ((op_a m η (-(kl : ℤ)) i).iterative_join h η) =
      weighted_integral_sum_additive_combinatorics_sieve m ((op_a m η (-(kl : ℤ)) i).iterative_join h η) ((op_a m η (-(kl : ℤ)) i).iterative_join h η) := by
    unfold weighted_integral_sum_additive_combinatorics_sieve
    symm
    refine Finset.sum_subset (Finset.range_mono hn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, (op_a m η (-(kl : ℤ)) i).iterative_join h η j μ = 0 := by
      intro μ
      unfold grid_function_type.iterative_join
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [pred_trace]
  refine (bilinear_form_bound_additive_combinatorics_sieve_3 measurable_precomp h1 hIs.1).trans ?_
  show (m : ℝ) * (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ m * (Real.log ε⁻¹ + 2)
  have hl := ceiling_sum_bound hη hε hε' h_coeff_integrality exists_compatible_beta
  have h2 := Real.log_two_lt_d9
  exact mul_le_mul_of_nonneg_left (by norm_num at h2; linarith) (Nat.cast_nonneg m)

theorem exp_of_ceiling_sum_bound {η ε : ℝ} (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl uniform_zero_bound : ℕ}
    (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / η⌉₊) (exists_compatible_beta : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ 3 / ε := by
  have hl := ceiling_sum_bound hη hε hε' h_coeff_integrality exists_compatible_beta
  have h32 : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h32
  norm_num at h32
  calc Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 3) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 3 / ε := by
        rw [Real.exp_add, Real.exp_log (inv_pos.2 hε), Real.exp_log (by norm_num)]
        ring

end spectral_character_approximation.Base.iterative_approximation_estimates.ceiling_shift_cone_bounds
