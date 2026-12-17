module

public import Proofs.zeta_approximation_sieve
public import Proofs.entropy_independent_family

@[expose] public section

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.entropy_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem entropy_bound_log_ratio_entropy_bound {Pl : Type} [Fintype Pl] {c : ℕ} (hc : c ≤ 2) (Y : product_finite_type → Pl → Fin (c + 1)) (hY : Loc Y)
    {J : ℝ} (left_kernel_of_one_minus_eps : 4 ≤ J) (hs : ∀ π, probability_x (fun o => Y o π ≠ 0) ≤ 2 / J) :
    H Y ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  classical
  have hloc : ∀ π, Loc fun ω => Y ω π := fun π => Loc.comp hY (fun f => f π)
  have j_squared_eq_neg_one : 0 < J := by linarith
  have exp_nilpotent_intertiner : Real.exp 1 ≤ J := by linarith [Real.exp_one_lt_d9]
  have h_log_lower_bound : 1 ≤ Real.log J := (Real.le_log_iff_exp_le j_squared_eq_neg_one).2 exp_nilpotent_intertiner
  have hypothesis_name_2 : ∀ π, H (fun ω => Y ω π) ≤ 10 * Real.log J / J := by
    intro π
    have hF := entropy_bound_by_cardinality (hloc π) (0 : Fin (c + 1))
    have hp0 : 0 ≤ probability_x (fun ω => Y ω π ≠ 0) := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.nonneg_modular_update_probability _
    have hp : probability_x (fun ω => Y ω π ≠ 0) ≤ 2 / J := hs π
    have ht : 2 / J ≤ 2⁻¹ := by rw [← one_div, div_le_div_iff₀ j_squared_eq_neg_one (by norm_num)]; linarith
    have height_of_finite_family_nonneg : 0 < 2 / J := by positivity
    have hmono : Real.binEntropy (probability_x fun ω => Y ω π ≠ 0) ≤ Real.binEntropy (2 / J) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨height_of_finite_family_nonneg.le, ht⟩ hp
    have hcard0 : 0 ≤ Real.log (Fintype.card (Fin (c + 1)) : ℝ) := by
      rw [Fintype.card_fin]; exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos c)
    have hcard : Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤ Real.log J := by
      rw [Fintype.card_fin]
      have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    have H_product_rule : probability_x (fun ω => Y ω π ≠ 0) * Real.log (Fintype.card (Fin (c + 1)) : ℝ) ≤
        2 / J * Real.log J :=
      mul_le_mul hp hcard hcard0 height_of_finite_family_nonneg.le
    have h1t : 0 < 1 - 2 / J := by linarith
    have l_ne_one : 1 - (1 - 2 / J)⁻¹ ≤ Real.log (1 - 2 / J) := Real.one_sub_inv_le_log_of_pos h1t
    have linear_le_tower : -(2 / J) ≤ (1 - 2 / J) * Real.log (1 - 2 / J) := by
      have := mul_le_mul_of_nonneg_left l_ne_one h1t.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ h1t.ne'] at this
      linarith
    have hlt : Real.log (2 / J) = Real.log 2 - Real.log J := Real.log_div (by norm_num) j_squared_eq_neg_one.ne'
    have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h_binomial_expansion : Real.binEntropy (2 / J) ≤ 2 / J * Real.log J + 2 / J := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      simp only [hlt]
      nlinarith [mul_nonneg height_of_finite_family_nonneg.le h_log_two_nonneg]
    have hfin : 2 / J * Real.log J + 2 / J + 2 / J * Real.log J ≤ 10 * Real.log J / J := by
      rw [div_mul_eq_mul_div, le_div_iff₀ j_squared_eq_neg_one]
      field_simp
      nlinarith
    linarith
  calc H Y ≤ ∑ π, H (fun ω => Y ω π) := additive_combinatorics_sieve.entropy_bound_log_ratio_entropy_bound Y hloc
    _ ≤ ∑ h_perm : Pl, 10 * Real.log J / J := Finset.sum_le_sum fun π _ => hypothesis_name_2 π
    _ = Fintype.card Pl * (10 * Real.log J / J) := by simp [Finset.sum_const, nsmul_eq_mul]

end spectral_character_approximation.canonical_submodule_pair.entropy_bound
