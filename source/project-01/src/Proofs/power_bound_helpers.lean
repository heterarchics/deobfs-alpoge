import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth

theorem power_bound_8t2_le_J {b : ℕ} {J t : ℝ} (hb : 20 ≤ b) (ht : 8 ≤ t)
    (left_kernel_of_one_minus_eps : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J := by
  have flat_subproperty_from_valuation_separation : (1 : ℝ) ≤ t := by linarith
  have h3 : t ^ 3 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)
  have z_sub_x_ne_zero : 8 * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  have e : t ^ 3 = t * t ^ 2 := by ring
  linarith

theorem power_bound_400Q14_le_t3 {Q : ℕ} {t : ℝ} (hQ : 100 ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    400 * (Q : ℝ) ^ 14 ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have one_minus_s_sq : 400 * (Q : ℝ) ^ 14 ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_smul_four_a : (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 = (Q : ℝ) ^ 16 := by ring
  have h_pow_lower : (Q : ℝ) ^ 16 ≤ (Q : ℝ) ^ 600 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
  have pow_600_eq : (Q : ℝ) ^ 600 = ((Q : ℝ) ^ 200) ^ 3 := by rw [← pow_mul]
  have h_poly_ineq_2 : ((Q : ℝ) ^ 200) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
  linarith

theorem condition_h_dyadic_partition_bound : condition_h_dyadic_partition_to_configuration_bound := by
  intro _ n b C Q c₀ J t hB hQ hn ht
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by linarith
  have h_matrix_eq_5 : (Q : ℝ) ≤ t := by
    calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
      _ ≤ t := ht
  have h_schanuel_eventually : (8 : ℝ) ≤ t := by linarith
  have left_kernel_of_one_minus_eps : 8 * t ^ 2 ≤ J := power_bound_8t2_le_J hB.b_lower_bound h_schanuel_eventually hB.growth_bound_ineq
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith [hB.U36_one_plus_U_bound]
  have h12 : (100 : ℝ) ≤ (Q : ℝ) ^ 12 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ h_q_plus_one_bound (show 1 ≤ 12 by norm_num))
  have h13 : (100 : ℝ) ≤ (Q : ℝ) ^ 13 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ h_q_plus_one_bound (show 1 ≤ 13 by norm_num))
  have h_div_le_2 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) h12
  have j_div_bound : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) h13
  have quotient_nonneg : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
  have h_j_div_q_nonneg : 0 ≤ J / (Q : ℝ) ^ 13 := by positivity
  have hmul : (Q : ℝ) ^ 13 * (J / (Q : ℝ) ^ 13) = J := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [size_set_main_implication_chain_2, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast (show i ≤ Q ^ 13 + 1 by omega)
      have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have homogeneous_poly_norm_bound_variety_ideal_tools : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hi' h_j_div_q_nonneg
      have ideal_restriction_norm_bound : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := mul_nonneg kernel_preservation_bounded_height_polynomials_and_eigenform_exi h_j_div_q_nonneg
      have e : ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) = J + J / (Q : ℝ) ^ 13 := by
        rw [add_mul, hmul, one_mul]
      have height_of_pair_u_one : 0 ≤ t ^ 2 := sq_nonneg t
      unfold size_offset_main_implication_chain_2
      constructor <;> linarith
  · have hc : (size_set_main_implication_chain_2 J t Q).card ≤ Q ^ 13 + 3 := by
      unfold size_set_main_implication_chain_2
      calc _ ≤ ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => size_offset_main_implication_chain_2 J t Q + i * (J / (Q : ℝ) ^ 13)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range (Q ^ 13 + 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = Q ^ 13 + 3 := by rw [Finset.card_range]
    have hc' : ((size_set_main_implication_chain_2 J t Q).card : ℝ) ≤ (Q : ℝ) ^ 13 + 3 := by exact_mod_cast hc
    have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
    have hp1 : (1 : ℝ) ≤ (Q : ℝ) ^ 13 := le_trans (by norm_num) h13
    have h4 : (Q : ℝ) ^ 13 + 3 ≤ 4 * (Q : ℝ) ^ 13 := by linarith
    have reduce_polynomial_identity_to_S : 100 * (n : ℝ) * (size_set_main_implication_chain_2 J t Q).card ≤ 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num)) (hc'.trans h4) (Nat.cast_nonneg _)
        (by positivity)
    have e : 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) = 400 * (Q : ℝ) ^ 14 := by ring
    linarith [power_bound_400Q14_le_t3 hQ ht]

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
