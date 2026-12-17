import Proofs.power_bound_threshold_existence
import Proofs.sieve_bilinear_implication_chain

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open NumberField Module
open bounded_height_framework.E (mem_sup_iff_sub_mul)

private theorem pow_exp_bound {X e s N : ℕ} (h : e * X + s < N) : 2 ^ s * X ^ e < 2 ^ N := by
  have h₁ : X ^ e ≤ 2 ^ (X * e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left X.lt_two_pow_self.le e
  calc 2 ^ s * X ^ e ≤ 2 ^ s * 2 ^ (X * e) := Nat.mul_le_mul_left _ h₁
    _ = 2 ^ (s + X * e) := (pow_add 2 s (X * e)).symm
    _ < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by rw [mul_comm X e]; omega)

private theorem log2_bounds {y : ℕ} (hy : y ≠ 0) :
    2 ^ Nat.log 2 y ≤ y ∧ y < 2 * 2 ^ Nat.log 2 y := by
  refine ⟨Nat.pow_log_le_self 2 hy, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) y
  rwa [pow_succ, mul_comm] at h

private theorem log_bound_by_Q_sq {Q j : ℕ} (hQ : 100 ≤ Q) (h : 2 ^ j ≤ 2 * Q ^ 42) :
    j ≤ Q ^ 2 := by
  have h₀ : 42 * Q + 1 < Q ^ 2 := by nlinarith
  have h₁ : 2 ^ 1 * Q ^ 42 < 2 ^ (Q ^ 2) := pow_exp_bound h₀
  rw [pow_one] at h₁
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega : 2 ^ j < 2 ^ (Q ^ 2))).le

private theorem log_bound_X_four {X n p : ℕ} (hX : 100 ≤ X) (hn : 1 ≤ n) (h_n_le_x_2 : n ≤ X)
    (hp : 2 ^ p ≤ 8 * (X ^ (200 * n)) ^ 4) : p + 1 ≤ X ^ 4 := by
  have h_nx_le_x2 : n * X ≤ X ^ 2 := by nlinarith
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have nx_pos : 1 ≤ n * X := Nat.mul_pos hn (by omega)
  have h₀ : 200 * n * 4 * X + 4 < X ^ 4 := by nlinarith [Nat.mul_le_mul hX₂ h_nx_le_x2]
  have h₁ : 2 ^ 4 * X ^ (200 * n * 4) < 2 ^ (X ^ 4) := pow_exp_bound h₀
  rw [← pow_mul] at hp
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num] at h₁
  have h₂ : 2 ^ (p + 1) < 2 ^ (X ^ 4) := by
    rw [pow_succ]
    omega
  have h₃ := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h₂
  omega

private theorem discriminant_log_bound_main_estimates_and_descent (F : Type) [Field F] [NumberField F] :
    (scaled_convolution_partition_identity F : ℝ) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (finrank ℚ F) = k := ⟨_, rfl⟩
  have h_bit_decode_eq : (scaled_convolution_partition_identity F : ℝ) = k + 2 := by
    unfold scaled_convolution_partition_identity
    rw [hk]
    push_cast
    ring
  rw [h_bit_decode_eq]
  rcases Nat.lt_or_ge 1 (finrank ℚ F) with h | h
  · have h₁ : 2 ^ (k - 1) < finrank ℚ F := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      rwa [hk, Nat.pred_eq_sub_one] at this
    have h₂ : (2 : ℝ) ^ (k - 1) < (finrank ℚ F : ℝ) := by exact_mod_cast h₁
    have h₃ := Real.log_lt_log (by positivity) h₂
    rw [Real.log_pow] at h₃
    have h₄ := Real.log_two_gt_d9
    have h₅ : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ k - 1 + 1)
    have h₆ : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h₄.le h₆]
  · have hk₀ : k = 0 := by
      rw [← hk]
      exact Nat.clog_of_right_le_one h 2
    rw [hk₀]
    push_cast
    linarith

private theorem B_bound {n p r Q V X : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) (image_bound : Q ≤ X)
    (hV : V ≤ X ^ 13) (hp : p + 1 ≤ X ^ 4) (hr : r + 1 ≤ X ^ 2) :
    Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ X ^ (200 * n) :=
  calc Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n)
      ≤ X ^ 100 * X ^ 13 * ((X ^ 4) ^ n * (X ^ 2) ^ n) := by gcongr
    _ = X ^ (113 + 6 * n) := by ring
    _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right hX (by omega)

private theorem power_bound_U_sixty {n X U : ℕ} (hX : 100 ≤ X) (h_n_le_x_2 : n ≤ X) (hn : 1 ≤ n)
    (hU : X ^ (200 * n) = U) : 10 ^ 6 * (mem_sup_iff_sub_mul 2000 n + 1) ^ 3 ≤ U ^ 60 := by
  have threshold_bound : mem_sup_iff_sub_mul 2000 n ≤ n + 2000 := by
    unfold mem_sup_iff_sub_mul
    omega
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have hX₃ : 1000000 ≤ X ^ 3 := by nlinarith
  have h_threshold_le_cubic : mem_sup_iff_sub_mul 2000 n + 1 ≤ X ^ 3 := by nlinarith
  have h₁₀ : 10 ^ 6 ≤ X ^ 3 := by
    norm_num
    exact hX₃
  calc 10 ^ 6 * (mem_sup_iff_sub_mul 2000 n + 1) ^ 3 ≤ X ^ 3 * (X ^ 3) ^ 3 :=
        Nat.mul_le_mul h₁₀ (Nat.pow_le_pow_left h_threshold_le_cubic 3)
    _ = X ^ 12 := by ring
    _ ≤ X ^ (200 * n * 60) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ = U ^ 60 := by rw [← hU, pow_mul]

private theorem U_pow_bound_B_a {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 1 ≤ Q) (hE : 12000 * n * K ≤ E) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) : (U : ℝ) ^ (60 * K) ≤ B * a ^ E := by
  have e₁ : (U : ℝ) ^ (60 * K) = (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K) := by
    rw [← hU, Nat.cast_pow, Nat.cast_mul, ← pow_mul, mul_pow]
    have e : 200 * n * (60 * K) = 12000 * n * K := by ring
    rw [e]
  have e₂ : (B : ℝ) = (2 * (Q : ℝ)) ^ E := by
    rw [hB]
    push_cast
    ring
  have hQ₁ : (1 : ℝ) ≤ 2 * Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  rw [e₁, e₂]
  calc (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K)
      ≤ (Q : ℝ) ^ (12000 * n * K) * (2 * a) ^ (12000 * n * K) := by gcongr
    _ = (2 * (Q : ℝ)) ^ (12000 * n * K) * a ^ (12000 * n * K) := by ring
    _ ≤ (2 * (Q : ℝ)) ^ E * a ^ E := by gcongr

private theorem U_pow_times_three_pow_bound {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a) (hQ : 2 ≤ Q)
    (hK : n + 1 ≤ K) (energy_eq : E = 12000 * n * K ^ 2) (hB : B = (2 * Q) ^ E) (hU : (Q * c) ^ (200 * n) = U) :
    ((U : ℝ) ^ 60 * 3 ^ (100 * n ^ 2)) ^ K ≤ B * a ^ E := by
  have hsum : 12000 * n * K + 100 * n ^ 2 * K ≤ E := by
    rw [energy_eq]
    calc _ ≤ 12000 * n * K * (n + 1) := by nlinarith [Nat.zero_le (n ^ 2 * K)]
      _ ≤ 12000 * n * K * K := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h₃ : (2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) ≤ B := by
    rw [hB]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) hsum))
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc _ ≤ ((2 * Q) ^ (12000 * n * K) : ℕ) * a ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) :=
        mul_le_mul_of_nonneg_right (U_pow_bound_B_a ha hca (by omega) le_rfl rfl hU) (by positivity)
    _ = ((2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) : ℕ) * a ^ (12000 * n * K) := by push_cast; ring
    _ ≤ B * a ^ E := mul_le_mul (Nat.cast_le.2 h₃) (pow_le_pow_right₀ ha ((Nat.le_add_right _ _).trans hsum)) (by positivity) (by positivity)

private theorem house_degree_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem one_le_one_plus_log_finrank (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have h : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  linarith [Real.log_nonneg h]

private theorem regulator_bound (F : Type) [Field F] [NumberField F] :
    0 ≤ log_three_times_bound_plus_house F ∧
      log_three_times_bound_plus_house F ≤ 5 * (1 + Real.log (finrank ℚ F)) + 2 * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hd₀ : (0 : ℝ) < finrank ℚ F := by linarith
  have hL := Real.log_nonneg hd
  have hD := house_degree_nonneg F
  have e : Real.log (3 * approximation_constant F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold approximation_constant
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) by ring]
    rw [Real.log_mul (mul_pos (by norm_num) (pow_pos hd₀ 2)).ne' (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (pow_pos hd₀ 2).ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h₆ : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have log_six_nonneg : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  unfold log_three_times_bound_plus_house
  rw [e]
  constructor <;> linarith

private theorem r_plus_one_bound {r n c d X : ℕ} (hr : r ≤ 40 * n * d) (hd : d ≤ 3 * c)
    (hnc : 100 * (n * c) ≤ X) (hX : 100 ≤ X) : r + 1 ≤ X ^ 2 := by
  have h₁ : 40 * n * d ≤ 120 * (n * c) :=
    calc 40 * n * d ≤ 40 * n * (3 * c) := Nat.mul_le_mul_left _ hd
      _ = 120 * (n * c) := by ring
  have h₂ : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X hX
  omega

private theorem combined_card_bound {q u b a D s f e J : ℝ} (hq : 0 ≤ q) (hs : s ≤ 5 * a + 2 * D)
    (h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + f) (h₁ : 5 * a + 9 * a ^ 2 + f ≤ u ^ 3) (q_le_u : q ≤ u)
    (h₃ : 3 * q ≤ b) (hD : 0 ≤ D) (h_u_fourth_bound : u ^ 4 ≤ e) (left_kernel_of_one_minus_eps : b * D + e ≤ J) :
    q * (s + (9 * a ^ 2 + D) + f) ≤ J := by
  have hu : 0 ≤ u := hq.trans q_le_u
  have h₄ := mul_le_mul_of_nonneg_left hs hq
  have h₅ : q * (5 * a + 9 * a ^ 2 + f) ≤ u ^ 4 :=
    calc q * (5 * a + 9 * a ^ 2 + f) ≤ u * u ^ 3 := mul_le_mul q_le_u h₁ h₀ hu
      _ = u ^ 4 := by ring
  have h₆ := mul_le_mul_of_nonneg_right h₃ hD
  linarith

private theorem real_inequality_chain_2 {w s ℓ a D u b e J : ℝ} (hw : 0 ≤ w) (hs : s ≤ 5 * a + 2 * D)
    (hℓ : ℓ ≤ u ^ 13) (hau : a ≤ u) (h_u_le_pow13 : u ≤ u ^ 13) (hu : 24 * u ^ 13 ≤ u ^ 14)
    (h_u_fourth_bound : u ^ 14 ≤ e) (he : 0 ≤ e) (hb : 1 ≤ b) (hD : 0 ≤ D) (left_kernel_of_one_minus_eps : b * D + e ≤ J) :
    4 * (w * (s + ℓ)) ≤ 10 * w * J := by
  have h₁ := mul_le_mul_of_nonneg_right hb hD
  have h₂ : 4 * (s + ℓ) ≤ 10 * J := by linarith
  calc 4 * (w * (s + ℓ)) = w * (4 * (s + ℓ)) := by ring
    _ ≤ w * (10 * J) := mul_le_mul_of_nonneg_left h₂ hw
    _ = 10 * w * J := by ring

theorem trivial_condition_holds : trivial_condition := by
  intro F _ _ n m J hn hnm left_kernel_of_one_minus_eps
  have hm : 1 ≤ m := hn.trans_le hnm
  obtain ⟨Q, hQ⟩ : ∃ Q, 100 * m ^ 3 = Q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, bounded_height_framework.E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530 = K := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, tower_exponent_bound_main_estimates_and_descent n = E := ⟨_, rfl⟩
  obtain ⟨B, b_le_approximation⟩ : ∃ B, tower_height_bound_main_estimates_and_descent n m = B := ⟨_, rfl⟩
  have energy_eq : E = 12000 * n * K ^ 2 := by
    rw [← hE, ← hK]
    rfl
  have hB : B = (2 * Q) ^ E := by
    rw [← b_le_approximation, tower_height_bound_main_estimates_and_descent, hE, ← hQ]
    congr 1
    ring
  unfold number_field_complexity_bound at left_kernel_of_one_minus_eps
  rw [hE, b_le_approximation] at left_kernel_of_one_minus_eps
  rw [hQ, b_le_approximation]
  have h_q_ge_100 : 100 ≤ Q := by
    have := Nat.one_le_pow 3 m hm
    omega
  have h_hundred_n_le_q : 100 * n ≤ Q := by
    rw [← hQ]
    exact Nat.mul_le_mul_left 100 (hnm.trans (Nat.le_self_pow (by norm_num) m))
  have n_lt_q : n ≤ Q := by omega
  have residue_ring_hom : n + 4 ≤ K := by
    rw [← hK, bounded_height_framework.E.main_result_estimates.exponent_bound_formula_main_result_estimates]
    omega
  have hK₂ : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  have e_lower_bound : 100 ≤ E := by
    rw [energy_eq]
    nlinarith
  have bound_2 : 12000 * n * K ≤ E := by
    rw [energy_eq]
    exact Nat.mul_le_mul_left _ hK₂
  refine ⟨?_, ?_⟩
  · rw [hB]
    calc Q ^ 13 ≤ (2 * Q) ^ 13 := Nat.pow_le_pow_left (by omega) 13
      _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a, a_norm_sq⟩ : ∃ a, 1 + Real.log (finrank ℚ F) = a := ⟨_, rfl⟩
  obtain ⟨D, h_disc_eq⟩ : ∃ D, normalized_log_discriminant_algebraic_number_theory_minkowski F = D := ⟨_, rfl⟩
  rw [a_norm_sq, h_disc_eq] at left_kernel_of_one_minus_eps
  have ha : 1 ≤ a := a_norm_sq ▸ one_le_one_plus_log_finrank F
  have hD : 0 ≤ D := h_disc_eq ▸ house_degree_nonneg F
  obtain ⟨c, hc⟩ : ∃ c, ⌈a⌉₊ = c := ⟨_, rfl⟩
  have hac : a ≤ c := hc ▸ Nat.le_ceil a
  have hc₁ : 1 ≤ c := by exact_mod_cast ha.trans hac
  have hca : (c : ℝ) ≤ 2 * a := by
    have := hc ▸ Nat.ceil_lt_add_one (zero_le_one.trans ha)
    linarith
  have h_bit_decode_eq : scaled_convolution_partition_identity F ≤ 3 * c := by
    have h := discriminant_log_bound_main_estimates_and_descent F
    rw [a_norm_sq] at h
    have h' : (scaled_convolution_partition_identity F : ℝ) ≤ 3 * c := h.trans (by linarith)
    exact_mod_cast h'
  obtain ⟨X, hX⟩ : ∃ X, Q * c = X := ⟨_, rfl⟩
  have image_bound : Q ≤ X := hX ▸ Nat.le_mul_of_pos_right Q hc₁
  have c_le_x : 100 * c ≤ X := hX ▸ Nat.mul_le_mul_right c h_q_ge_100
  have hnc : 100 * n * c ≤ X := hX ▸ Nat.mul_le_mul_right c h_hundred_n_le_q
  have h_lower_bound_19 : 100 ≤ X := h_q_ge_100.trans image_bound
  have h_n_le_x_2 : n ≤ X := n_lt_q.trans image_bound
  have h_idempotent_eq : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X h_lower_bound_19
  obtain ⟨U, hU⟩ : ∃ U, X ^ (200 * n) = U := ⟨_, rfl⟩
  have sq_le_u : X ^ 2 ≤ U := hU ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have h_x_le_u : X ≤ U := (Nat.le_self_pow two_ne_zero X).trans sq_le_u
  have lower_bound_400 : 400 ≤ U := by omega
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have h_u_lower : (400 : ℝ) ≤ U := by exact_mod_cast lower_bound_400
  obtain ⟨V, hV⟩ : ∃ V, 10 ^ 13 * n ^ 6 * scaled_convolution_partition_identity F ^ 2 = V := ⟨_, rfl⟩
  have bit_decode_lower_bound : 2 ≤ scaled_convolution_partition_identity F := by
    unfold scaled_convolution_partition_identity
    omega
  have poly_inequality : V ≤ X ^ 13 := by
    have h₁ : n ^ 6 ≤ n ^ 13 := Nat.pow_le_pow_right hn (by norm_num)
    have h₂ : c ^ 2 ≤ c ^ 13 := Nat.pow_le_pow_right hc₁ (by norm_num)
    rw [← hV, ← hX]
    calc 10 ^ 13 * n ^ 6 * scaled_convolution_partition_identity F ^ 2 ≤ 10 ^ 13 * n ^ 6 * (3 * c) ^ 2 := by gcongr
      _ = 9 * 10 ^ 13 * (n ^ 6 * c ^ 2) := by ring
      _ ≤ 100 ^ 13 * (n ^ 13 * c ^ 13) := by
        gcongr
        norm_num
      _ = (100 * n) ^ 13 * c ^ 13 := by ring
      _ ≤ (Q * c) ^ 13 := by
        rw [mul_pow Q]
        gcongr
  have h_vol_lower_bound : 8 ≤ V := by
    have hx : 1 ≤ n ^ 6 * scaled_convolution_partition_identity F ^ 2 := Nat.mul_pos (pow_pos hn 6) (pow_pos (by omega) 2)
    rw [← hV, mul_assoc]
    calc 8 ≤ 10 ^ 13 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  obtain ⟨p, hp⟩ : ∃ p, Nat.log 2 (8 * U ^ 4) = p := ⟨_, rfl⟩
  obtain ⟨j₀, hj⟩ : ∃ j₀, Nat.log 2 (2 * Q ^ 42) = j₀ := ⟨_, rfl⟩
  obtain ⟨hp₁, hp₂⟩ :=
    hp ▸ log2_bounds (y := 8 * U ^ 4) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)).ne'
  obtain ⟨hj₁, hj₂⟩ :=
    hj ▸ log2_bounds (y := 2 * Q ^ 42) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 42)).ne'
  have hpX : p + 1 ≤ X ^ 4 := log_bound_X_four h_lower_bound_19 hn h_n_le_x_2 (hU ▸ hp₁)
  have h_factorization_13 : ∀ r : ℕ, r ≤ 40 * n * scaled_convolution_partition_identity F →
      Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U := by
    intro r hr
    have hr₂ : r + 1 ≤ X ^ 2 :=
      r_plus_one_bound hr h_bit_decode_eq (by rw [← mul_assoc]; exact hnc) h_lower_bound_19
    exact hU ▸ B_bound hn (by omega) image_bound poly_inequality hpX hr₂
  have v_le_bound_expr : (U : ℝ) ^ (60 * K) ≤ B * a ^ E :=
    U_pow_bound_B_a ha hca (by omega) bound_2 hB (hX ▸ hU)
  have hB₁ : (1 : ℝ) ≤ B := by
    have : 1 ≤ B := hB ▸ Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hJs : (B : ℝ) * D + B * a ^ E ≤ J := by
    rw [← mul_add]
    exact left_kernel_of_one_minus_eps
  have hBD : 0 ≤ (B : ℝ) * D := mul_nonneg (by linarith) hD
  obtain ⟨t, hUt, weighted_sum_bound_sieve_approximation_implications, h_intro_hypothesis⟩ := power_of_two_bounds.threshold_existence_proof n ((U : ℝ) ^ 60) J hn (one_le_pow₀ hU₁) (by
    rw [hK]
    exact (U_pow_times_three_pow_bound ha hca (by omega) (by omega) energy_eq hB (hX ▸ hU)).trans (by linarith))
  have hcU : (c : ℝ) ≤ U := by exact_mod_cast (by omega : c ≤ U)
  have haU : a ≤ U := hac.trans hcU
  have u_le_u_sq : (U : ℝ) ≤ (U : ℝ) ^ 2 := le_self_pow₀ hU₁ (by norm_num)
  have h_cubic : 400 * (U : ℝ) ^ 2 ≤ (U : ℝ) ^ 3 := by
    rw [show (U : ℝ) ^ 3 = U * U ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h_u_lower (by positivity)
  have h_pow_le_pow_19 : (U : ℝ) ^ 4 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have pow_le_pow_right_2 : (U : ℝ) ^ 14 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have u_pow_ineq : 24 * (U : ℝ) ^ 13 ≤ (U : ℝ) ^ 14 := by
    rw [show (U : ℝ) ^ 14 = U * U ^ 13 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have u_le_u_pow_13 : (U : ℝ) ≤ (U : ℝ) ^ 13 := le_self_pow₀ hU₁ (by norm_num)
  obtain ⟨h_regulator_bound, hS₁⟩ := regulator_bound F
  rw [a_norm_sq, h_disc_eq] at hS₁
  have h_norm_bound_7 : degree_dependent_constant F = 9 * a ^ 2 + D := by
    rw [← a_norm_sq, ← h_disc_eq]
    rfl
  have threshold_le_u : threshold_H F n ≤ (U : ℝ) := by
    have h₁ : 100 * n * scaled_convolution_partition_identity F ≤ X ^ 2 :=
      calc 100 * n * scaled_convolution_partition_identity F ≤ 100 * n * (3 * c) := Nat.mul_le_mul_left _ h_bit_decode_eq
        _ = 3 * (100 * n * c) := by ring
        _ ≤ 100 * X := by omega
        _ ≤ X ^ 2 := h_idempotent_eq
    have h₂ : (100 * n * scaled_convolution_partition_identity F) ^ (n + 3) ≤ U :=
      calc (100 * n * scaled_convolution_partition_identity F) ^ (n + 3) ≤ (X ^ 2) ^ (n + 3) := Nat.pow_le_pow_left h₁ _
        _ = X ^ (2 * n + 6) := by ring
        _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = U := hU
    unfold threshold_H
    exact_mod_cast h₂
  have threshold_nonneg_3 : 0 ≤ threshold_H F n := by
    unfold threshold_H
    positivity
  have h_pow_le_3 : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U :=
      hU ▸ (Nat.pow_le_pow_left image_bound 100).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast this
  have h_cubic_bound_5 : 3 * (Q : ℝ) ^ 100 ≤ B := by
    have : 3 * Q ^ 100 ≤ B := by
      rw [hB]
      calc 3 * Q ^ 100 ≤ 2 ^ 100 * Q ^ 100 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (2 * Q) ^ 100 := (mul_pow 2 Q 100).symm
        _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hsize : (Q : ℝ) ^ 100 * (log_three_times_bound_plus_house F + degree_dependent_constant F + threshold_H F n) ≤ J := by
    rw [h_norm_bound_7]
    have ha₂ : a ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) haU 2
    have h₁ : 5 * a + 9 * a ^ 2 + threshold_H F n ≤ (U : ℝ) ^ 3 := by linarith
    have h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + threshold_H F n := by
      have := sq_nonneg a
      linarith
    exact combined_card_bound (by positivity) hS₁ h₀ h₁ h_pow_le_3 h_cubic_bound_5 hD (h_pow_le_pow_19.trans v_le_bound_expr) hJs
  have log_pow_u_bound : Real.log (((U ^ 13 : ℕ) : ℝ) + 1) ≤ (U : ℝ) ^ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((U ^ 13 : ℕ) : ℝ) + 1 by positivity)
    push_cast at this ⊢
    linarith
  have hlift : 4 * threshold_T F n (U ^ 13) ≤ V * J := by
    have hw : (0 : ℝ) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (scaled_convolution_partition_identity F : ℝ) ^ 2 := by positivity
    have hVr : (V : ℝ) = 10 * (10 ^ 12 * (n : ℝ) ^ 6 * (scaled_convolution_partition_identity F : ℝ) ^ 2) := by
      rw [← hV]
      push_cast
      ring
    unfold threshold_T
    rw [hVr]
    exact real_inequality_chain_2 hw hS₁ log_pow_u_bound haU u_le_u_pow_13 u_pow_ineq (pow_le_pow_right_2.trans v_le_bound_expr) (by linarith) hB₁ hD hJs
  have h_decode_le : scaled_convolution_partition_identity F ≤ U := by omega
  have total_coeff_degree : constant_log_degree_bound F ≤ t := by
    have h₁ : 10 * a ≤ (X : ℝ) := by
      have : ((100 * c : ℕ) : ℝ) ≤ X := by exact_mod_cast c_le_x
      push_cast at this
      linarith
    have h₂ : (X : ℝ) ^ 2 ≤ U := by exact_mod_cast sq_le_u
    have h₃ : constant_log_degree_bound F = 100 * a ^ 2 := by
      rw [← a_norm_sq]
      rfl
    rw [h₃]
    calc 100 * a ^ 2 = (10 * a) ^ 2 := by ring
      _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h₁ 2
      _ ≤ U := h₂
      _ ≤ (U : ℝ) ^ 60 := le_self_pow₀ hU₁ (by norm_num)
      _ ≤ _ := hUt
  have log_disc_le_degree_const : normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ degree_dependent_constant F := by
    rw [h_norm_bound_7, h_disc_eq]
    have := sq_nonneg a
    linarith
  have h_snd_eq_zero : 10 ^ 6 * ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ^ 3 ≤ t := by
    have h₁ : ((10 ^ 6 * (mem_sup_iff_sub_mul 2000 n + 1) ^ 3 : ℕ) : ℝ) ≤ ((U ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast power_bound_U_sixty h_lower_bound_19 h_n_le_x_2 hn hU
    push_cast at h₁
    have e : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    rw [e]
    exact h₁.trans hUt
  exact ⟨V, U, p, j₀, t, ⟨h_q_ge_100, hn, n_lt_q, h_vol_lower_bound, hUt⟩,
    ⟨by omega, hp₁, by omega, hj₁, log_bound_by_Q_sq h_q_ge_100 hj₁⟩, h_factorization_13, ⟨h_decode_le, total_coeff_degree⟩,
    ⟨hlift, h_regulator_bound, log_disc_le_degree_const, hsize⟩, ⟨h_snd_eq_zero, weighted_sum_bound_sieve_approximation_implications, h_intro_hypothesis⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
