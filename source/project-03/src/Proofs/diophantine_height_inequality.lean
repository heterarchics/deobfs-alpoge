module
public import Proofs.coprime_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

theorem height_inequality_with_parameters (h_defect_term_2 : real_inequality_chain_diophantine_approximation_bounds_3) {n d k r K h e t₀ : ℕ} {κ β scaled_square_minus_linear_minus_one la lm lie_subalgebra_from_embedding G J lam s : ℝ}
    (hG : parameter_constraints_diophantine_approximation_bounds_3_4 n d k r K h e t₀ (κ + β) β) (hlH : 0 < scaled_square_minus_linear_minus_one) (left_kernel_of_one_minus_eps : J = 4 * ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one)
    (is_homogeneous_3 : lam = scaled_square_minus_linear_minus_one / J) (hs : s = 1 / ((K : ℝ) + e)) (h_la_ne_zero : 0 ≤ la) (hla : 2 * k * la ≤ scaled_square_minus_linear_minus_one) (v_lm_nonneg : 0 ≤ lm)
    (hlm : lm ≤ d * (1 + s) * scaled_square_minus_linear_minus_one) (hlu : scaled_square_minus_linear_minus_one - la ≤ lie_subalgebra_from_embedding) (has_deriv_g : lm - la - (d - κ) * scaled_square_minus_linear_minus_one + 3 / 2 * β * scaled_square_minus_linear_minus_one ≤ G) :
    0 ≤ lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / scaled_square_minus_linear_minus_one)) ∧
      lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / scaled_square_minus_linear_minus_one)) + 1 / k ≤
        (K * lie_subalgebra_from_embedding + ((t₀ : ℝ) - 2) * G) / J := by
  obtain ⟨-, ht₀, contrapositive_vanishing_witt_vector, hn, -, -, h_field_le, hdk, hrk, -, hdt, -, -, hnr, -, ideal_restriction_norm_bound⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have k_plus_e_pos : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast contrapositive_vanishing_witt_vector
  have term_gviksv : (K : ℝ) + e ≤ k := by exact_mod_cast h_field_le
  have d_le_k : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  have h_r_le_k_2 : 2 * (r : ℝ) ^ 2 + 7 ≤ k := by exact_mod_cast hrk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_t0_le_quarter : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hdt' : (d : ℝ) * ((t₀ : ℝ) - 1) ≤ K + e := by
    have h := hdt
    have h1 : 1 ≤ t₀ := by omega
    have : ((d * (t₀ - 1) : ℕ) : ℝ) ≤ ((K + e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h1] at this
    exact this
  have h_pos_3 : 0 < J := by rw [left_kernel_of_one_minus_eps]; positivity
  have lam_le_v_sq : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [is_homogeneous_3, left_kernel_of_one_minus_eps]; field_simp
  have h_lam_nonneg : 0 ≤ lam := by rw [lam_le_v_sq]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsk : 1 / (k : ℝ) ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le (by linarith) term_gviksv
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_r_le_k : (r : ℝ) ≤ k := by nlinarith
  have h_height_ineq_3 : 1 / (k : ℝ) ≤ β := by
    have h2 : 2 * (1 : ℝ) * 1 ≤ β * r := by
      have : 2 * (1 : ℝ) * 1 ≤ 2 * (n : ℝ) * ((d : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        nlinarith
      exact_mod_cast (le_trans this (by exact_mod_cast hnr))
    have beta_ne_zero : 0 ≤ β := by
      by_contra hb; push_neg at hb; nlinarith
    rw [div_le_iff₀ transition_matrix_existence]
    nlinarith
  have h_cc_nonzero : 0 ≤ la / scaled_square_minus_linear_minus_one := div_nonneg h_la_ne_zero hlH.le
  have hη : la / scaled_square_minus_linear_minus_one ≤ 1 / (2 * k) := by
    rw [div_le_div_iff₀ hlH (by positivity)]; linarith
  have h_vanishing : la / scaled_square_minus_linear_minus_one ≤ β / 2 := by
    calc la / scaled_square_minus_linear_minus_one ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ β / 2 := by linarith
  have h_theta_bound_9 : la / scaled_square_minus_linear_minus_one ≤ s / 2 := by
    calc la / scaled_square_minus_linear_minus_one ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ s / 2 := by linarith
  have omega1_relation : 0 ≤ lm / scaled_square_minus_linear_minus_one := div_nonneg v_lm_nonneg hlH.le
  have hM : lm / scaled_square_minus_linear_minus_one ≤ (1 + s) * d := by
    rw [div_le_iff₀ hlH]; linarith
  have h_scaled_bound_14 : (1 - la / scaled_square_minus_linear_minus_one) * scaled_square_minus_linear_minus_one ≤ lie_subalgebra_from_embedding := by
    have : (1 - la / scaled_square_minus_linear_minus_one) * scaled_square_minus_linear_minus_one = scaled_square_minus_linear_minus_one - la := by field_simp
    rw [this]; exact hlu
  have hG' : (lm / scaled_square_minus_linear_minus_one - la / scaled_square_minus_linear_minus_one - (d - (κ + β)) + β / 2) * scaled_square_minus_linear_minus_one ≤ G := by
    have : (lm / scaled_square_minus_linear_minus_one - la / scaled_square_minus_linear_minus_one - (d - (κ + β)) + β / 2) * scaled_square_minus_linear_minus_one = lm - la - (d - κ) * scaled_square_minus_linear_minus_one + 3 / 2 * β * scaled_square_minus_linear_minus_one := by
      field_simp; ring
    rw [this]; exact has_deriv_g
  have log_bound := h_defect_term_2 d K e t₀ k (κ + β) β (la / scaled_square_minus_linear_minus_one) s scaled_square_minus_linear_minus_one (lm / scaled_square_minus_linear_minus_one) lie_subalgebra_from_embedding G (by omega) hs h_cc_nonzero h_vanishing h_theta_bound_9 hlH.le omega1_relation
    hM ht₀ (by exact_mod_cast transition_matrix_existence) h_scaled_bound_14 hG' ideal_restriction_norm_bound
  have theorem_aux : (0 : ℝ) ≤ (1 + s) * d := by positivity
  refine ⟨mul_nonneg h_lam_nonneg ?_, ?_⟩
  · have h1 : ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / scaled_square_minus_linear_minus_one) ≤ ((t₀ : ℝ) - 1) * ((1 + s) * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((t₀ : ℝ) - 1) * ((1 + s) * d) ≤ (1 + s) * (K + e) := by
      have : ((t₀ : ℝ) - 1) * ((1 + s) * d) = (1 + s) * ((d : ℝ) * ((t₀ : ℝ) - 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdt' (by linarith)
    linarith
  · rw [le_div_iff₀ h_pos_3]
    have hb_result_2 : lam * J = scaled_square_minus_linear_minus_one := by rw [is_homogeneous_3]; field_simp
    have h_inv_k_le_h_j : 1 / (k : ℝ) * J = 4 * ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one / k := by rw [left_kernel_of_one_minus_eps]; field_simp
    have : (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / scaled_square_minus_linear_minus_one)) + 1 / k) * J =
        (1 + s) * (K + e) * scaled_square_minus_linear_minus_one - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / scaled_square_minus_linear_minus_one) * scaled_square_minus_linear_minus_one + 4 * ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one / k := by
      rw [add_mul, h_inv_k_le_h_j]
      have : lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / scaled_square_minus_linear_minus_one)) * J =
          (lam * J) * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / scaled_square_minus_linear_minus_one)) := by ring
      rw [this, hb_result_2]; ring
    rw [this]
    exact log_bound

theorem height_inequality_simplified {n d k r K h e t₀ : ℕ} {κ β scaled_square_minus_linear_minus_one lx ly J lam s : ℝ} (hG : parameter_constraints_diophantine_approximation_bounds_3_4 n d k r K h e t₀ κ β)
    (hlH : 0 < scaled_square_minus_linear_minus_one) (rank_subset_le : scaled_square_minus_linear_minus_one ≤ lx) (hensel_lift_result : scaled_square_minus_linear_minus_one ≤ ly) (left_kernel_of_one_minus_eps : J = 4 * ((d : ℝ) + 2) * scaled_square_minus_linear_minus_one) (is_homogeneous_3 : lam = scaled_square_minus_linear_minus_one / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨hh, -, contrapositive_vanishing_witt_vector, -, -, -, -, hdk, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have k_plus_e_pos : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast contrapositive_vanishing_witt_vector
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have d_le_k : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have h_pos_3 : 0 < J := by rw [left_kernel_of_one_minus_eps]; positivity
  have lam_le_v_sq : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [is_homogeneous_3, left_kernel_of_one_minus_eps]; field_simp
  have h_lam_nonneg : 0 ≤ lam := by rw [lam_le_v_sq]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h_matroid_closure : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) k_plus_e_pos
  refine ⟨mul_nonneg h_lam_nonneg (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [is_homogeneous_3]; exact div_le_div_of_nonneg_right rank_subset_le h_pos_3.le
  have hy : lam ≤ ly / J := by rw [is_homogeneous_3]; exact div_le_div_of_nonneg_right hensel_lift_result h_pos_3.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have h_recursion_snd : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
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

end bounded_height_framework.diophantine_approximation_bounds_2
