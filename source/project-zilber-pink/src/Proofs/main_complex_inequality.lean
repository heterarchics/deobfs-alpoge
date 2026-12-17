module
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_complex_inequality

theorem linear_bound_on_c {M a c : ℕ} (hM : 1 ≤ M) (hc : 1000 * (a + 2) * M ≤ c) :
    (M + 1) * (21 * a + 132) ≤ c := by
  nlinarith [Nat.mul_le_mul_left a hM]

set_option maxHeartbeats 800000 in
theorem main_complex_inequality_2 {T β N R G' eigendecomposition_data cartan_matrix_condition B₁ B₂ supported_by_K_only : ℝ} {c c₁ C_map_subtype_commutes k : ℕ}
    (hT : 2 ≤ T) (supported_by_k_3 : 1 ≤ supported_by_K_only) (c_lt_length : supported_by_K_only ^ 10 ≤ T) (hβ : T ^ c ≤ β) (hR : 1 ≤ R) (h_radius_bound_2 : R ^ c ≤ β)
    (hN1 : 1 ≤ N) (hN : N ≤ (T ^ 20) ^ c₁ + 1) (one_le_pow_bound : 1 ≤ G') (hG' : Real.log (β * G') ≤ T ^ 20)
    (h_witness_76 : C_map_subtype_commutes ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (C_map_subtype_commutes + 2) * (k + 2) * (c₁ + 2) ≤ c) (hc₁ : 100 ≤ c₁)
    (h_b1_nonneg : 0 ≤ B₁) (hB₁ : B₁ ≤ (N * T ^ k) ^ (c₁ + 2)) (h_approx_seq : 0 ≤ B₂) (hB₂ : B₂ ≤ (N * T ^ k) ^ (c₁ + 2))
    (h_lattice_le_one : 1 ≤ eigendecomposition_data) (hRs : eigendecomposition_data ≤ (N * R * T ^ 20) ^ C_map_subtype_commutes + (T ^ k) ^ (c₁ + 110)) (cartan_nonneg : 0 ≤ cartan_matrix_condition)
    (hBs : cartan_matrix_condition ≤ N * G' + (N * R * T ^ 20) ^ C_map_subtype_commutes + β * (T ^ k) ^ c₁) :
    2 * (N * R * T ^ 20 * Real.log (β * G')) ^ C_map_subtype_commutes + 2 * B₁ + B₂ +
        100 * supported_by_K_only * eigendecomposition_data * Real.log (100 * eigendecomposition_data / ((T ^ k) ^ 20)⁻¹) +
        100 * supported_by_K_only ^ 3 * (22 * eigendecomposition_data + 56) * Real.log (100 * supported_by_K_only * (22 * eigendecomposition_data + 56) *
          (2 * cartan_matrix_condition + 2 * B₁ + 100 * supported_by_K_only * eigendecomposition_data * Real.log (100 * eigendecomposition_data / ((T ^ k) ^ 20)⁻¹) + B₂ + 3) / ((T ^ k) ^ 20)⁻¹) ^ 2 ≤
      N * β := by
  simp only [div_inv_eq_mul]
  have analytic_approx_3 : (1:ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0:ℝ) ≤ T := by linarith
  have one_le_exp_beta : (1:ℝ) ≤ β := le_trans (one_le_pow₀ analytic_approx_3) hβ
  have beta_ne_zero : (0:ℝ) ≤ β := by linarith
  have r_nonneg : (0:ℝ) ≤ R := by linarith
  have valuation_bound_submodule_2 : (0:ℝ) ≤ N := by linarith
  have spec_map_comp_eq : (0:ℝ) ≤ supported_by_K_only := by linarith
  have h_pos_product_2 : (0:ℝ) ≤ eigendecomposition_data := by linarith
  have h_pow_nonneg_3 : (0:ℝ) ≤ G' := by linarith
  obtain ⟨M0, omega1_relation⟩ : ∃ M0 : ℕ, M0 = (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  have k_plus_two_le_m0 : k + 2 ≤ M0 := by rw [omega1_relation]; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = T ^ M0 * R := ⟨_, rfl⟩
  have alt_path_symplectic : 1 ≤ T ^ M0 := one_le_pow₀ analytic_approx_3
  have hg1 : 1 ≤ g := by rw [hg]; exact one_le_mul_of_one_le_of_one_le alt_path_symplectic hR
  have hg0 : 0 ≤ g := by linarith
  have h_threshold_le_t : ∀ j, j ≤ M0 → T ^ j ≤ g := fun j hj => by
    rw [hg]
    calc T ^ j ≤ T ^ M0 := pow_le_pow_right₀ analytic_approx_3 hj
      _ ≤ T ^ M0 * R := le_mul_of_one_le_right (by linarith) hR
  have h_witness_7 : R ≤ g := by rw [hg]; exact le_mul_of_one_le_left r_nonneg alt_path_symplectic
  have t_le_g : T ≤ g := by simpa using h_threshold_le_t 1 (by omega)
  have h_g_lower_bound : (100:ℝ) ≤ g := by
    have h2 : (2:ℝ) ^ 7 ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    have := h_threshold_le_t 7 (by omega)
    norm_num at h2; linarith
  have hgp : ∀ a b : ℕ, a ≤ b → g ^ a ≤ g ^ b := fun a b h => pow_le_pow_right₀ hg1 h
  have one_le_pow_4 : ∀ a : ℕ, 1 ≤ g ^ a := fun a => one_le_pow₀ hg1
  have hgn : ∀ n : ℕ, (n:ℝ) ≤ g ^ n := fun n => by
    have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n
    have h2 : (2:ℝ) ^ n ≤ g ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    norm_num at h1; linarith
  have hN' : N ≤ T ^ (20 * c₁ + 1) := by
    have e1 : (T ^ 20) ^ c₁ = T ^ (20 * c₁) := by rw [← pow_mul]
    have e2 : T ^ (20 * c₁ + 1) = T ^ (20 * c₁) * T := pow_succ _ _
    have h1 : (1:ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ analytic_approx_3
    have h2 := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ T ^ (20 * c₁))
    rw [e2]; rw [e1] at hN; linarith
  have h_param_bound_5 : N ≤ g := hN'.trans (h_threshold_le_t _ (by omega))
  have h_t_le_sq : T ^ 20 ≤ g := h_threshold_le_t 20 (by omega)
  have jac_det_field : 1 ≤ β * G' := one_le_mul_of_one_le_of_one_le one_le_exp_beta one_le_pow_bound
  have l_pos : 0 ≤ Real.log (β * G') := Real.log_nonneg jac_det_field
  have h_indicator_sum : Real.log (β * G') ≤ g := hG'.trans h_t_le_sq
  have h_product_bound_8 : N * R * T ^ 20 ≤ g ^ 3 := by
    calc N * R * T ^ 20 ≤ g * g * g := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ 3 := by ring
  have hA : 2 * (N * R * T ^ 20 * Real.log (β * G')) ^ C_map_subtype_commutes ≤ g ^ (21 * C_map_subtype_commutes + 131) := by
    have h1 : N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 4 := by
      calc N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 3 * g := by
            gcongr
            all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
        _ = g ^ 4 := by ring
    have h2 : (N * R * T ^ 20 * Real.log (β * G')) ^ C_map_subtype_commutes ≤ g ^ (4 * C_map_subtype_commutes) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 C_map_subtype_commutes
    have h3 : g ^ (4 * C_map_subtype_commutes + 1) = g ^ (4 * C_map_subtype_commutes) * g := pow_succ _ _
    have h4 := hgp (4 * C_map_subtype_commutes + 1) (21 * C_map_subtype_commutes + 131) (by omega)
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (4 * C_map_subtype_commutes))
    linarith
  have p_adic_instances : 2 * B₁ + B₂ ≤ g ^ 3 := by
    have h_meet_step : N * T ^ k ≤ (T ^ (k + 2)) ^ 2 := by
      calc N * T ^ k ≤ T ^ (20 * c₁ + 1) * T ^ k := mul_le_mul_of_nonneg_right hN' (by positivity)
        _ = T ^ (20 * c₁ + 1 + k) := (pow_add T (20 * c₁ + 1) k).symm
        _ ≤ T ^ ((k + 2) * 2) := pow_le_pow_right₀ analytic_approx_3 (by omega)
        _ = (T ^ (k + 2)) ^ 2 := by rw [pow_mul]
    have hP : (N * T ^ k) ^ (c₁ + 2) ≤ g ^ 2 := by
      calc (N * T ^ k) ^ (c₁ + 2) ≤ ((T ^ (k + 2)) ^ 2) ^ (c₁ + 2) :=
            pow_le_pow_left₀ (by positivity) h_meet_step _
        _ = (T ^ M0) ^ 2 := by rw [omega1_relation]; ring
        _ ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) (h_threshold_le_t M0 le_rfl) 2
    have h3 : g ^ 3 = g ^ 2 * g := pow_succ _ _
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (3:ℝ) ≤ g) (pow_nonneg hg0 2)
    linarith
  have hB : 2 * B₁ + B₂ ≤ g ^ (21 * C_map_subtype_commutes + 131) := p_adic_instances.trans (hgp _ _ (by omega))
  have h_theta_2 : (N * R * T ^ 20) ^ C_map_subtype_commutes ≤ g ^ (3 * C_map_subtype_commutes) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_product_bound_8 C_map_subtype_commutes
  have h_lattice_bound : eigendecomposition_data ≤ g ^ (3 * C_map_subtype_commutes + 4) := by
    have h2 : (T ^ k) ^ (c₁ + 110) ≤ g ^ 3 := by
      calc (T ^ k) ^ (c₁ + 110) = T ^ (k * (c₁ + 110)) := by rw [← pow_mul]
        _ ≤ T ^ (M0 * 3) := pow_le_pow_right₀ analytic_approx_3 (by rw [omega1_relation]; nlinarith [Nat.mul_le_mul_left k hc₁])
        _ = (T ^ M0) ^ 3 := by rw [pow_mul]
        _ ≤ g ^ 3 := pow_le_pow_left₀ (by positivity) (h_threshold_le_t M0 le_rfl) 3
    have h3 := hgp (3 * C_map_subtype_commutes) (3 * C_map_subtype_commutes + 3) (by omega)
    have h4 := hgp 3 (3 * C_map_subtype_commutes + 3) (by omega)
    have h5 : g ^ (3 * C_map_subtype_commutes + 4) = g ^ (3 * C_map_subtype_commutes + 3) * g := pow_succ _ _
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (3 * C_map_subtype_commutes + 3))
    linarith
  have h_pow_le_pow_7 : (T ^ k) ^ 20 ≤ g ^ 20 := pow_le_pow_left₀ (by positivity) (h_threshold_le_t k (by omega)) 20
  have h_pow_bound_6 : (1:ℝ) ≤ (T ^ k) ^ 20 := one_le_pow₀ (one_le_pow₀ analytic_approx_3)
  have supported_by_bound : supported_by_K_only ≤ g := (le_self_pow₀ supported_by_k_3 (by norm_num : (10:ℕ) ≠ 0)).trans (c_lt_length.trans t_le_g)
  set span_of_bilinear_pair := 100 * eigendecomposition_data * (T ^ k) ^ 20 with hX1
  have p_adic_modular_reduction_ge_one : 1 ≤ span_of_bilinear_pair := by
    rw [hX1]; exact one_le_mul_of_one_le_of_one_le (by linarith) h_pow_bound_6
  have complexification_tensor_lift_2 : Real.log span_of_bilinear_pair ≤ g ^ (3 * C_map_subtype_commutes + 25) := by
    calc Real.log span_of_bilinear_pair ≤ span_of_bilinear_pair := Real.log_le_self (by linarith)
      _ ≤ g * g ^ (3 * C_map_subtype_commutes + 4) * g ^ 20 := by
          rw [hX1]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (3 * C_map_subtype_commutes + 25) := by ring
  have field_descent_valuation_4 : 0 ≤ Real.log span_of_bilinear_pair := Real.log_nonneg p_adic_modular_reduction_ge_one
  have valuation_compat_2 : 0 ≤ 100 * supported_by_K_only * eigendecomposition_data * Real.log span_of_bilinear_pair := by positivity
  have hC : 100 * supported_by_K_only * eigendecomposition_data * Real.log span_of_bilinear_pair ≤ g ^ (6 * C_map_subtype_commutes + 31) := by
    calc 100 * supported_by_K_only * eigendecomposition_data * Real.log span_of_bilinear_pair ≤ g * g * g ^ (3 * C_map_subtype_commutes + 4) * g ^ (3 * C_map_subtype_commutes + 25) := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (6 * C_map_subtype_commutes + 31) := by ring
  have hC' : 100 * supported_by_K_only * eigendecomposition_data * Real.log span_of_bilinear_pair ≤ g ^ (21 * C_map_subtype_commutes + 131) := hC.trans (hgp _ _ (by omega))
  have h_rat_expansion : cartan_matrix_condition ≤ g * G' + g ^ (3 * C_map_subtype_commutes) + β * g := by
    have h1 : (T ^ k) ^ c₁ ≤ g := by rw [← pow_mul]; exact h_threshold_le_t _ (by rw [omega1_relation]; nlinarith)
    linarith [mul_le_mul_of_nonneg_right h_param_bound_5 h_pow_nonneg_3, mul_le_mul_of_nonneg_left h1 beta_ne_zero]
  set Z := β * G' with one_point_weighted_sum_probabilistic_independence_bounds
  set w := g ^ (6 * C_map_subtype_commutes + 31) with hw
  have hw1 : 1 ≤ w := one_le_pow_4 _
  have h_approx_bound_19 : g ≤ w := by simpa using hgp 1 (6 * C_map_subtype_commutes + 31) (by omega)
  have g_le_z : G' ≤ Z := by
    have := mul_le_mul_of_nonneg_right one_le_exp_beta h_pow_nonneg_3; rw [one_mul] at this; rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact this
  have h_kg_tau_le_beta : β ≤ Z := by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact le_mul_of_one_le_right beta_ne_zero one_le_pow_bound
  set I := 2 * cartan_matrix_condition + 2 * B₁ + 100 * supported_by_K_only * eigendecomposition_data * Real.log span_of_bilinear_pair + B₂ + 3 with hI
  have I_cubed_eq_neg_I : 3 ≤ I := by rw [hI]; linarith
  have hI' : I ≤ 11 * (w * Z) := by
    have e1 : g * G' ≤ w * Z := mul_le_mul h_approx_bound_19 g_le_z h_pow_nonneg_3 (by linarith)
    have e2 : β * g ≤ w * Z := by
      have := mul_le_mul h_kg_tau_le_beta h_approx_bound_19 hg0 (by linarith : 0 ≤ Z); linarith [mul_comm Z w]
    have g_inverse_lipschitz : g ^ (3 * C_map_subtype_commutes) ≤ w := hgp _ _ (by omega)
    have eventually_property_c_at_top : g ^ 3 ≤ w := hgp _ _ (by omega)
    have bounded_height_and_index_main_implication : w ≤ w * Z := le_mul_of_one_le_right (by linarith) jac_det_field
    have nonzero_weight_existence_main_implication_chains_2 : 1 ≤ w * Z := one_le_mul_of_one_le_of_one_le hw1 jac_det_field
    rw [hI]; linarith
  set Y := 100 * supported_by_K_only * (22 * eigendecomposition_data + 56) * I * (T ^ k) ^ 20 with hY
  have h_r_bound_le_qy : 1 ≤ Y := by
    rw [hY]
    have a1 : 1 ≤ 100 * supported_by_K_only := by linarith
    have a2 : 1 ≤ 22 * eigendecomposition_data + 56 := by linarith
    have a3 : 1 ≤ I := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 a2) a3) h_pow_bound_6
  have h_kappa_prop : Y ≤ g ^ (9 * C_map_subtype_commutes + 59) * Z := by
    have a1 : 100 * supported_by_K_only ≤ g * g := mul_le_mul h_g_lower_bound supported_by_bound spec_map_comp_eq hg0
    have a2 : 22 * eigendecomposition_data + 56 ≤ 78 * g ^ (3 * C_map_subtype_commutes + 4) := by linarith
    calc Y ≤ (g * g) * (78 * g ^ (3 * C_map_subtype_commutes + 4)) * (11 * (w * Z)) * g ^ 20 := by
          rw [hY]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 858 * ((g * g) * g ^ (3 * C_map_subtype_commutes + 4) * w * g ^ 20 * Z) := by ring
      _ ≤ (g * g) * ((g * g) * g ^ (3 * C_map_subtype_commutes + 4) * w * g ^ 20 * Z) := by
          apply mul_le_mul_of_nonneg_right (by linarith [mul_le_mul h_g_lower_bound h_g_lower_bound (by norm_num) hg0] : (858:ℝ) ≤ g * g)
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (9 * C_map_subtype_commutes + 59) * Z := by rw [hw]; ring
  have h_log_y_eq : Real.log Y ≤ g ^ (9 * C_map_subtype_commutes + 61) := by
    have hgl : Real.log g ≤ g := Real.log_le_self hg0
    have log_g_nonneg : 0 ≤ Real.log g := Real.log_nonneg hg1
    have hn := hgn (9 * C_map_subtype_commutes + 59)
    calc Real.log Y ≤ Real.log (g ^ (9 * C_map_subtype_commutes + 59) * Z) := Real.log_le_log (by linarith) h_kappa_prop
      _ = ((9 * C_map_subtype_commutes + 59 : ℕ) : ℝ) * Real.log g + Real.log Z := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
      _ ≤ g ^ (9 * C_map_subtype_commutes + 59) * g + g := by
          gcongr
      _ ≤ g ^ (9 * C_map_subtype_commutes + 61) := by
          have e1 : g ^ (9 * C_map_subtype_commutes + 61) = g ^ (9 * C_map_subtype_commutes + 59) * g * g := by ring
          have u1 : g ≤ g ^ (9 * C_map_subtype_commutes + 59) * g := le_mul_of_one_le_left hg0 (one_le_pow_4 _)
          have double_submodule_via_product := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (by linarith : 0 ≤ g ^ (9 * C_map_subtype_commutes + 59) * g)
          linarith
  have h_log_pos_3 : 0 ≤ Real.log Y := Real.log_nonneg h_r_bound_le_qy
  have hD : 100 * supported_by_K_only ^ 3 * (22 * eigendecomposition_data + 56) * Real.log Y ^ 2 ≤ g ^ (21 * C_map_subtype_commutes + 131) := by
    have a1 : supported_by_K_only ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ spec_map_comp_eq supported_by_bound 3
    have a2 : 22 * eigendecomposition_data + 56 ≤ 78 * g ^ (3 * C_map_subtype_commutes + 4) := by linarith
    have a3 : Real.log Y ^ 2 ≤ (g ^ (9 * C_map_subtype_commutes + 61)) ^ 2 := pow_le_pow_left₀ h_log_pos_3 h_log_y_eq 2
    calc 100 * supported_by_K_only ^ 3 * (22 * eigendecomposition_data + 56) * Real.log Y ^ 2
        ≤ g * g ^ 3 * (78 * g ^ (3 * C_map_subtype_commutes + 4)) * (g ^ (9 * C_map_subtype_commutes + 61)) ^ 2 := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 78 * g ^ (21 * C_map_subtype_commutes + 130) := by ring
      _ ≤ g * g ^ (21 * C_map_subtype_commutes + 130) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hg0 _)
      _ = g ^ (21 * C_map_subtype_commutes + 131) := by ring
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc
    have : 0 < 1000 * (C_map_subtype_commutes + 2) * (k + 2) * (c₁ + 2) := by positivity
    omega
  have m_01_eq_ba : 1 ≤ M0 := by omega
  have exp_nilpotent_intertiner : (M0 + 1) * (21 * C_map_subtype_commutes + 132) ≤ c := by
    have e : 1000 * (C_map_subtype_commutes + 2) * (k + 2) * (c₁ + 2) = 1000 * (C_map_subtype_commutes + 2) * M0 := by rw [omega1_relation]; ring
    rw [e] at hc
    exact linear_bound_on_c m_01_eq_ba hc
  have hfin : g ^ (21 * C_map_subtype_commutes + 132) ≤ β := by
    have h : (g ^ (21 * C_map_subtype_commutes + 132)) ^ c ≤ β ^ c := by
      calc (g ^ (21 * C_map_subtype_commutes + 132)) ^ c
          = (T ^ c) ^ (M0 * (21 * C_map_subtype_commutes + 132)) * (R ^ c) ^ (21 * C_map_subtype_commutes + 132) := by rw [hg]; ring
        _ ≤ β ^ (M0 * (21 * C_map_subtype_commutes + 132)) * β ^ (21 * C_map_subtype_commutes + 132) := by
          gcongr
        _ = β ^ ((M0 + 1) * (21 * C_map_subtype_commutes + 132)) := by ring
        _ ≤ β ^ c := pow_le_pow_right₀ one_le_exp_beta exp_nilpotent_intertiner
    exact (pow_le_pow_iff_left₀ (by positivity) beta_ne_zero hc0).1 h
  have h4 : 4 * g ^ (21 * C_map_subtype_commutes + 131) ≤ g ^ (21 * C_map_subtype_commutes + 132) := by
    have e : g ^ (21 * C_map_subtype_commutes + 132) = g ^ (21 * C_map_subtype_commutes + 131) * g := pow_succ _ _
    have := mul_le_mul_of_nonneg_left (by linarith : (4:ℝ) ≤ g) (pow_nonneg hg0 (21 * C_map_subtype_commutes + 131))
    linarith
  have h_norm_not_dvd : β ≤ N * β := le_mul_of_one_le_left beta_ne_zero hN1
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_complex_inequality
