import Proofs.diophantine_auxiliary_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 MvPolynomial

theorem parameter_inequality_bound_liouville_witt_cardinality {n d k K h e t₀ : ℕ} {κ scaled_square_minus_linear_minus_one ly J lam s : ℝ} (hG : parameter_constraints_diophantine_approximation_bounds_3_3 n d k K
    h e t₀ κ) (hlH : 0 < scaled_square_minus_linear_minus_one)
    (hensel_lift_result : scaled_square_minus_linear_minus_one ≤ ly) (left_kernel_of_one_minus_eps : J = 4 * ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one) (is_homogeneous_2 : lam = scaled_square_minus_linear_minus_one / J) (hs : s = 1 / ((K : ℝ) +
        e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, contrapositive_vanishing_witt_vector, -, -, -, -, -, -, bound_monotone_exponent, ideal_restriction_norm_bound⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have k_plus_e_pos : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast contrapositive_vanishing_witt_vector
  have h_pos_2 : 0 < J := by rw [left_kernel_of_one_minus_eps]; positivity
  have lam_le_v_sq : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [is_homogeneous_2, left_kernel_of_one_minus_eps]; field_simp
  have h_lam_nonneg : 0 ≤ lam := by rw [lam_le_v_sq]; positivity
  have hsK : (1 + s) * ((K : ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg h_lam_nonneg (by linarith), ?_⟩
  have h1 : (K : ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [is_homogeneous_2]; exact div_le_div_of_nonneg_right hensel_lift_result h_pos_2.le
  have h2 : 1 / (k : ℝ) ≤ lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by
    have h3 : 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k : ℝ) = 1 / (4 * ((d : ℝ) + 2)) * (4 * ((d : ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [lam_le_v_sq]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : lam * ((K : ℝ) + e + 1 - κ * ((t₀ : ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith

theorem lam_bound_product_inequality {n d k K h e t₀ : ℕ} {κ scaled_square_minus_linear_minus_one lx ly J lam s : ℝ} (hG : parameter_constraints_diophantine_approximation_bounds_3_3 n d k
    K h e t₀ κ) (hlH : 0 < scaled_square_minus_linear_minus_one)
    (rank_subset_le : scaled_square_minus_linear_minus_one ≤ lx) (hensel_lift_result : scaled_square_minus_linear_minus_one ≤ ly) (left_kernel_of_one_minus_eps : J = 4 * ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one) (is_homogeneous_2 : lam = scaled_square_minus_linear_minus_one / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧ lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h
        : ℕ) * (ly / J) := by
  obtain ⟨-, hh, contrapositive_vanishing_witt_vector, -, -, -, -, hdk, -, -, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have k_plus_e_pos : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast contrapositive_vanishing_witt_vector
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have d_le_k : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have h_pos_2 : 0 < J := by rw [left_kernel_of_one_minus_eps]; positivity
  have lam_le_v_sq : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [is_homogeneous_2, left_kernel_of_one_minus_eps]; field_simp
  have h_lam_nonneg : 0 ≤ lam := by rw [lam_le_v_sq]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h_matroid_closure : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) k_plus_e_pos
  refine ⟨mul_nonneg h_lam_nonneg (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [is_homogeneous_2]; exact div_le_div_of_nonneg_right rank_subset_le h_pos_2.le
  have hy : lam ≤ ly / J := by rw [is_homogeneous_2]; exact div_le_div_of_nonneg_right hensel_lift_result h_pos_2.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx
      (Nat.cast_nonneg _)
  have h_recursion_snd : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg _)
  have group_action_jet_smoothness : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left h_matroid_closure (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) d_le_k
      _ = 1 * lam := by rw [lam_le_v_sq, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' h_lam_nonneg
  push_cast at hx3 h_recursion_snd ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
