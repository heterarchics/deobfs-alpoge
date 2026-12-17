module
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.parameter_and_ceiling_bounds

theorem nat_ceil_le_two_mul_parameter_and_ceiling_bounds {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
  linarith

theorem ceiling_product_bounds {c : ℕ} {T lo hi lam : ℝ} (hT : 100 ≤ T) (hlo : 0 < lo) (lo_le_lam : lo ≤ lam)
    (is_homogeneous_2 : lam ≤ 8 * T ^ 5 * hi) :
    (T ^ 24) ^ c ≤ ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ∧
      ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo / (4 * (T ^ 24) ^ c) ≤ lam / ((⌈lam / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ : ℕ) : ℝ) := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (one_le_pow₀ analytic_approx_3)
  have hx1 : (1 : ℝ) ≤ lam / lo := (one_le_div hlo).mpr lo_le_lam
  have imaginary_part_inequality : (1 : ℝ) ≤ ⌈lam / lo⌉₊ := hx1.trans (Nat.le_ceil _)
  have main_implication_one_holds_number_theoretic_transfer := nat_ceil_le_two_mul_parameter_and_ceiling_bounds hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := Nat.le_ceil _
  have exponential_inverse_for_level_two := nat_ceil_le_two_mul_parameter_and_ceiling_bounds hP1
  have h_lam_nonneg : 0 < lam := hlo.trans_le lo_le_lam
  have hkle : (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := by
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ (2 * (lam / lo)) * (2 * (T ^ 24) ^ c) :=
          mul_le_mul main_implication_one_holds_number_theoretic_transfer exponential_inverse_for_level_two (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (lam / lo) * (T ^ 24) ^ c := by ring
  have transition_matrix_existence : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := by
    have : (0 : ℝ) < ⌈(T ^ 24) ^ c⌉₊ := by linarith
    exact mul_pos (by linarith) this
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · calc (T ^ 24) ^ c = 1 * (T ^ 24) ^ c := (one_mul _).symm
      _ ≤ (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ := mul_le_mul imaginary_part_inequality hm1 (by positivity) (by linarith)
  · have field_descent_to_polynomial : 32 * T ^ 5 ≤ 40 * T ^ 24 := by
      have : T ^ 5 ≤ T ^ 24 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
      have : 0 ≤ T ^ 5 := by positivity
      linarith
    have h_ratio_nonneg : 0 ≤ hi / lo := by
      have : 0 ≤ hi := by
        by_contra hneg
        have hneg : hi < 0 := not_le.mp hneg
        have : 8 * T ^ 5 * hi < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
        linarith
      positivity
    calc (⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊ ≤ 4 * (lam / lo) * (T ^ 24) ^ c := hkle
      _ ≤ 4 * (8 * T ^ 5 * hi / lo) * (T ^ 24) ^ c := by gcongr
      _ = (hi / lo) * (T ^ 24) ^ c * (32 * T ^ 5) := by ring
      _ ≤ (hi / lo) * (T ^ 24) ^ c * (40 * T ^ 24) := by gcongr
      _ = 40 * (hi / lo) * (T ^ 24) ^ (c + 1) := by ring
  · rw [div_le_div_iff₀ (by positivity) transition_matrix_existence]
    calc lo * ((⌈lam / lo⌉₊ : ℝ) * ⌈(T ^ 24) ^ c⌉₊) ≤ lo * (4 * (lam / lo) * (T ^ 24) ^ c) := by gcongr
      _ = lam * (4 * (T ^ 24) ^ c) := by field_simp

theorem ceiling_product_plus_one_bounds {c : ℕ} {T lo hi : ℝ} (hT : 100 ≤ T) (hlo : 0 < lo) (hlh : lo < hi) :
    8 * hi / lo + 1 ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      (T ^ 24) ^ c ≤ ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1) ∧
      lo ≤ 2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ)) ∧
      ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ) *
          (2 * lo * (1 - 1 / ((8 * ⌈hi / lo⌉₊ * ⌈(T ^ 24) ^ c⌉₊ + 1 : ℕ) : ℝ))) ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ analytic_approx_3 (by norm_num))
  have hP1 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have hx1 : (1 : ℝ) ≤ hi / lo := (one_le_div hlo).mpr hlh.le
  have imaginary_part_inequality : hi / lo ≤ (⌈hi / lo⌉₊ : ℝ) := Nat.le_ceil _
  have main_implication_one_holds_number_theoretic_transfer := nat_ceil_le_two_mul_parameter_and_ceiling_bounds hx1
  have hm1 : (T ^ 24) ^ c ≤ (⌈(T ^ 24) ^ c⌉₊ : ℝ) := Nat.le_ceil _
  have exponential_inverse_for_level_two := nat_ceil_le_two_mul_parameter_and_ceiling_bounds hP1
  set a : ℝ := (⌈hi / lo⌉₊ : ℝ) with ha
  set m : ℝ := (⌈(T ^ 24) ^ c⌉₊ : ℝ) with hm
  set P : ℝ := (T ^ 24) ^ c with hP
  set x : ℝ := hi / lo with hx
  have ham : x * 1 ≤ a * m := mul_le_mul imaginary_part_inequality (hP1.trans hm1) (by norm_num) (by linarith)
  have a_m_le_product : a * m ≤ (2 * x) * (2 * P) := mul_le_mul main_implication_one_holds_number_theoretic_transfer exponential_inverse_for_level_two (by linarith) (by linarith)
  have transfer_prop_a : (2 : ℝ) ≤ 8 * a * m + 1 := by nlinarith
  have h_k_pos : (0 : ℝ) < 8 * a * m + 1 := by linarith
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : 8 * hi / lo = 8 * x := by rw [hx]; ring
    rw [this]; nlinarith
  · nlinarith
  · have hxP : 1 ≤ x * P := one_le_mul_of_one_le_of_one_le hx1 hP1
    calc 8 * a * m + 1 ≤ 8 * ((2 * x) * (2 * P)) + x * P := by nlinarith
      _ = x * P * 33 := by ring
      _ ≤ x * P * (40 * T ^ 24) := by gcongr; linarith
      _ = 40 * x * (T ^ 24) ^ (c + 1) := by rw [hP]; ring
  · have : 1 / (8 * a * m + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) transfer_prop_a
    nlinarith
  · have heq : (8 * a * m + 1) * (2 * lo * (1 - 1 / (8 * a * m + 1))) = 16 * lo * (a * m) := by
      field_simp; ring
    rw [heq]
    have rank_subset_le : lo * x = hi := by rw [hx]; field_simp
    calc 16 * lo * (a * m) ≤ 16 * lo * ((2 * x) * (2 * P)) := by gcongr
      _ = 64 * (lo * x) * P := by ring
      _ = 64 * hi * P := by rw [rank_subset_le]
      _ ≤ 66 * hi * (P * T ^ 24) := by
          have hhi : 0 ≤ hi := by linarith
          have : P ≤ P * T ^ 24 := le_mul_of_one_le_right (by linarith) (by linarith)
          nlinarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by rw [hP]; ring

theorem parameter_bounds_for_iteration {c C : ℕ} {S T lo hi lam : ℝ} {Y k : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hTS : T ^ 24 ≤ S) (hlo : 1 ≤ lo) (hlh : lo < hi) (hX : (S * hi / lo) ^ C ≤ lo)
    (hY : (hi * S) ^ C ≤ Y) (is_homogeneous_2 : 0 < lam) (hk : (k : ℝ) ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1))
    (ht : lo / (4 * (T ^ 24) ^ c) ≤ lam / k) (h_lam_upper_bound : lam ≤ 66 * hi * (T ^ 24) ^ (c + 1)) :
    ((k : ℝ) * T ^ 24) ^ c ≤ lam / k ∧ lam ^ c ≤ Y ∧ lam ≤ hi * (T ^ 24) ^ (c + 2) := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have hR : (100 : ℝ) ≤ T ^ 24 := hT.trans (le_self_pow₀ analytic_approx_3 (by norm_num))
  set R : ℝ := T ^ 24 with r_def
  have hS : (100 : ℝ) ≤ S := hR.trans hTS
  have h_lo_nonneg_2 : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have hx1 : (1 : ℝ) ≤ hi / lo := (one_le_div h_lo_nonneg_2).mpr hlh.le
  have h_mul_div_assoc : S * hi / lo = S * (hi / lo) := by ring
  have h_step_cond : S ≤ S * hi / lo := by rw [h_mul_div_assoc]; exact le_mul_of_one_le_right (by linarith) hx1
  set X : ℝ := S * hi / lo with h_ratio_quantity_eq
  have h_lower_bound_19 : (100 : ℝ) ≤ X := hS.trans h_step_cond
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have galois_root_ge_one : R ≤ X := hTS.trans h_step_cond
  have fourier_parity : (c + 3) * c + (c + 1) ≤ C := by nlinarith
  have implies_euclidean_plane : (c + 2) * c ≤ C := by nlinarith
  have h_35 : lam ≤ hi * R ^ (c + 2) := by
    calc lam ≤ 66 * hi * R ^ (c + 1) := h_lam_upper_bound
      _ ≤ R * hi * R ^ (c + 1) := by gcongr; linarith
      _ = hi * R ^ (c + 2) := by ring
  refine ⟨?_, ?_, h_35⟩
  · have h_k_le_d : (k : ℝ) * R ≤ X ^ (c + 3) := by
      calc (k : ℝ) * R ≤ 40 * (hi / lo) * R ^ (c + 1) * R := by gcongr
        _ = 40 * ((hi / lo) * R) * R ^ (c + 1) := by ring
        _ ≤ X * X * X ^ (c + 1) := by
            have h1 : (hi / lo) * R ≤ X := by
              have := mul_le_mul_of_nonneg_left hTS (by positivity : (0 : ℝ) ≤ hi / lo)
              calc (hi / lo) * R ≤ (hi / lo) * S := this
                _ = X := by rw [h_mul_div_assoc]; ring
            have h2 : R ^ (c + 1) ≤ X ^ (c + 1) := pow_le_pow_left₀ (by linarith) galois_root_ge_one _
            gcongr; linarith
        _ = X ^ (c + 3) := by ring
    have h_complexity_bound_2 : 4 * R ^ c ≤ X ^ (c + 1) := by
      calc 4 * R ^ c ≤ X * X ^ c :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) galois_root_ge_one c) (by positivity) (by linarith)
        _ = X ^ (c + 1) := by ring
    have v_le_bound_expr : X ^ ((c + 3) * c) * (4 * R ^ c) ≤ lo := by
      calc X ^ ((c + 3) * c) * (4 * R ^ c) ≤ X ^ ((c + 3) * c) * X ^ (c + 1) := by gcongr
        _ = X ^ ((c + 3) * c + (c + 1)) := (pow_add X _ _).symm
        _ ≤ X ^ C := pow_le_pow_right₀ hX1 fourier_parity
        _ ≤ lo := hX
    calc ((k : ℝ) * R) ^ c ≤ (X ^ (c + 3)) ^ c := pow_le_pow_left₀ (by positivity) h_k_le_d c
      _ = X ^ ((c + 3) * c) := by rw [← pow_mul]
      _ ≤ lo / (4 * R ^ c) := by rw [le_div_iff₀ (by positivity)]; exact v_le_bound_expr
      _ ≤ lam / k := ht
  · have h_aeval_in_set : (1 : ℝ) ≤ hi * S := by nlinarith
    have hl : lam ≤ (hi * S) ^ (c + 2)     := by
      calc lam ≤ hi * R ^ (c + 2) := h_35
        _ ≤ hi * S ^ (c + 2) := by gcongr
        _ ≤ hi ^ (c + 2) * S ^ (c + 2)     := by
            gcongr; exact le_self_pow₀     hhi (by omega)
        _ = (hi * S) ^ (c + 2) := by ring
    calc lam ^ c ≤ ((hi * S) ^ (c + 2))    ^ c := pow_le_pow_left₀ is_homogeneous_2.le hl c
      _ = (hi * S) ^ ((c + 2) * c) := by   rw [← pow_mul]
      _ ≤ (hi * S) ^ C := pow_le_pow_right₀ h_aeval_in_set implies_euclidean_plane
      _ ≤ Y := hY

end additive_combinatorics_sieve.parameter_and_ceiling_bounds
