import Proofs.dirichlet_approximation_2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open Complex Real

def diophantine_upper_bound (M a b c g κ : ℕ) : ℕ :=
  16 * κ ^ (M + g * (72 * b + 32 * c) + 16 * κ ^ M + 18 * a * c + 24)

theorem unit_circle_exponential_form {l : ℂ} (hl : ‖l‖ = 1) :
    ∃ ξ : ℝ, ∀ (m : ℕ) (p : ℤ), l ^ m = exp (↑(2 * π * (m * ξ - p)) * I) := by
  refine ⟨arg l / (2 * π), fun m p => ?_⟩
  have hl' : l = exp (↑(arg l) * I) := by
    have := norm_mul_exp_arg_mul_I l
    rw [hl] at this
    simpa using this.symm
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have h1 : (↑(2 * π * (m * (arg l / (2 * π)) - p)) : ℂ) * I =
      m * (↑(arg l) * I) - p * (2 * π * I) := by
    push_cast
    field_simp
  rw [h1, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one, Complex.exp_nat_mul, ← hl']

theorem exp_minus_one_norm_le_abs (θ : ℝ) : ‖exp (↑θ * I) - 1‖ ≤ |θ| := by
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem trig_polynomial_neg_first_case {A B C g₀ θ : ℝ} {b c g q m : ℕ} (hA : 0 < A) (prod_in_weight_submodule : A ≤ b)
    (hB : |B| ≤ b) (hC : |C| ≤ c) (hg : 0 < g) (hg₀ : 1 / (g : ℝ) ≤ -g₀)
    (hq : g * (72 * b + 32 * c) ≤ q) (hm : m < 2 * q) (hθ : |θ| < 2 * π / q) :
    (A * m + C) * (1 - Real.cos θ) + B * Real.sin θ + g₀ < 0 := by
  have hb1 : (1 : ℝ) ≤ b := by
    have : (0 : ℝ) < b := lt_of_lt_of_le hA prod_in_weight_submodule
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro h; simp [h] at this)
  have h_g_le_n_3 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have q_ne_zero_x : (g : ℝ) * (72 * b + 32 * c) ≤ q := by exact_mod_cast hq
  have nat_cast_mul_eq : (1 : ℝ) ≤ g * (72 * b + 32 * c) :=
    one_le_mul_of_one_le_of_one_le h_g_le_n_3 (by have : (0 : ℝ) ≤ c := Nat.cast_nonneg c; linarith)
  have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith
  have h_abs_m_eq : (m : ℝ) + 1 ≤ 2 * q := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_nonneg_product_2 : q * |θ| < 2 * π := by rwa [lt_div_iff₀ zero_character_bounded_denominator, mul_comm] at hθ
  have hpi := Real.pi_lt_d2
  have pi_pos_2 := Real.pi_pos
  have pi_sq_ge_one : π * π < 10 := by nlinarith
  have h_sq_bound_4 : (q * |θ|) ^ 2 ≤ 40 := by
    have := mul_self_le_mul_self (by positivity) h_nonneg_product_2.le
    calc (q * |θ|) ^ 2 = (q * |θ|) * (q * |θ|) := by ring
      _ ≤ (2 * π) * (2 * π) := this
      _ ≤ 40 := by nlinarith
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hP : A * m + C ≤ 2 * b * q + c := by
    have : A * m ≤ b * (2 * q) :=
      mul_le_mul prod_in_weight_submodule (by linarith : (m : ℝ) ≤ 2 * q) hm0 (by positivity)
    linarith [le_abs_self C]
  have h_p_nonneg : (0 : ℝ) ≤ 2 * b * q + c := by positivity
  have t1 : (A * m + C) * (1 - Real.cos θ) ≤ (2 * b * q + c) * (θ ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_right hP h1).trans (mul_le_mul_of_nonneg_left h2 h_p_nonneg)
  have nz_witness : q * ((2 * b * q + c) * (θ ^ 2 / 2)) ≤ 40 * b + 20 * c := by
    have e : q * ((2 * b * q + c) * (θ ^ 2 / 2)) = (b + c / (2 * q)) * (q * |θ|) ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp
    rw [e]
    have cq_ne_zero : (c : ℝ) / (2 * q) ≤ c / 2 := by
      apply div_le_div_of_nonneg_left hc0 (by norm_num)
      linarith
    have : (0 : ℝ) ≤ b + c / (2 * q) := by positivity
    have := mul_le_mul_of_nonneg_left h_sq_bound_4 this
    linarith
  have t2 : q * (B * Real.sin θ) ≤ 7 * b := by
    have hs := Real.abs_sin_le_abs (x := θ)
    have : B * Real.sin θ ≤ b * |θ| := by
      calc B * Real.sin θ ≤ |B * Real.sin θ| := le_abs_self _
        _ = |B| * |Real.sin θ| := abs_mul _ _
        _ ≤ b * |θ| := mul_le_mul hB hs (abs_nonneg _) (by positivity)
    have h3 : q * (b * |θ|) ≤ 7 * b := by
      have : (b : ℝ) * (q * |θ|) ≤ b * (2 * π) :=
        mul_le_mul_of_nonneg_left h_nonneg_product_2.le (by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_left this zero_character_bounded_denominator.le
    linarith
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : q * g₀ ≤ -(72 * b + 32 * c) := by
    have : (72 * b + 32 * c : ℝ) ≤ q * (1 / g) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_left hg₀ zero_character_bounded_denominator.le
    linarith
  have hsum : q * ((A * m + C) * (1 - Real.cos θ) + B * Real.sin θ + g₀) < 0 := by
    have := mul_le_mul_of_nonneg_left t1 zero_character_bounded_denominator.le
    rw [mul_add, mul_add]
    linarith
  by_contra hcon
  have := mul_nonneg zero_character_bounded_denominator.le (le_of_not_gt hcon)
  linarith

theorem trig_polynomial_neg_second_case {A B C θ : ℝ} {a c q m : ℕ} (ha : 0 < a) (hA : 1 / (a : ℝ) ≤ A)
    (hC : |C| ≤ c) (hB : 7 * A ≤ |B|) (hq : 18 * a * c + 24 ≤ q) (hm : m < q) (h_b_theta_nonneg : B * θ < 0)
    (hθ : |θ| < 4 * π / q) : (A * m + C) * (1 - Real.cos θ) + B * Real.sin θ < 0 := by
  have h_ceil_bound_2 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_poly_coeff_nonneg : 0 < A := lt_of_lt_of_le (by positivity) hA
  have q_ne_zero_x : (18 * a * c + 24 : ℝ) ≤ q := by exact_mod_cast hq
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have q_lower_bound_2 : (24 : ℝ) ≤ q := by
    have : (0 : ℝ) ≤ 18 * a * c := by positivity
    linarith
  have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith
  have h_abs_m_eq : (m : ℝ) + 1 ≤ q := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpi := Real.pi_lt_d2
  have pi_pos_2 := Real.pi_pos
  have h_siegel_exists : θ ≠ 0 := by rintro rfl; simp at h_b_theta_nonneg
  have ht : 0 < |θ| := abs_pos.mpr h_siegel_exists
  have h_nonneg_product_2 : q * |θ| < 4 * π := by rwa [lt_div_iff₀ zero_character_bounded_denominator, mul_comm] at hθ
  have h_b_theta_eq : B * θ = -(|B| * |θ|) := by
    rcases lt_or_gt_of_ne h_siegel_exists with h | h
    · have hB0 : 0 < B := by nlinarith
      rw [abs_of_pos hB0, abs_of_neg h]; ring
    · have hB0 : B < 0 := by nlinarith
      rw [abs_of_neg hB0, abs_of_pos h]; ring
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have s_in_open_unit_ball : B * Real.sin θ ≤ -(|B| * |θ|) + |B| * (|θ| ^ 3 / 6) := by
    have hs := Real.abs_sub_sin_le θ
    have : B * (θ - Real.sin θ) ≥ -(|B| * (|θ| ^ 3 / 6)) := by
      have := abs_le.mp (show |B * (θ - Real.sin θ)| ≤ |B| * (|θ| ^ 3 / 6) by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg B))
      linarith [this.1]
    linarith
  have hP : A * m + C ≤ A * q + c := by
    have := mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) ≤ q) h_poly_coeff_nonneg.le
    linarith [le_abs_self C]
  have h_p_nonneg : 0 ≤ A * q + c := by positivity
  have t1 : (A * m + C) * (1 - Real.cos θ) ≤ (A * q + c) * (|θ| ^ 2 / 2) := by
    rw [sq_abs]
    exact (mul_le_mul_of_nonneg_right hP h1).trans (mul_le_mul_of_nonneg_left h2 h_p_nonneg)
  have h_theta_bound_2 : |θ| ^ 2 ≤ 160 / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_self_le_mul_self (by positivity) h_nonneg_product_2.le
    have pi_sq_ge_one : π * π < 10 := by nlinarith
    calc |θ| ^ 2 * q ^ 2 = (q * |θ|) * (q * |θ|) := by ring
      _ ≤ (4 * π) * (4 * π) := this
      _ ≤ 160 := by nlinarith
  have norm_inv_two_rat_le_one : (576 : ℝ) ≤ q ^ 2 := by nlinarith
  have h_theta_sq_bound : |θ| ^ 2 ≤ 160 / 576 := h_theta_bound_2.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) norm_inv_two_rat_le_one)
  have cq_ne_zero : (q : ℝ) * (A * 7 / 20) ≥ 2 * π * c := by
    have one_le_pow_eighteen : (18 * a * c : ℝ) * A ≥ 18 * c := by
      have := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 18 * a * c by positivity)
      rw [show (18 * a * c : ℝ) * (1 / a) = 18 * c by field_simp] at this
      linarith
    have h_coeff_bounded : (q : ℝ) * A ≥ 18 * c := by
      have := mul_le_mul_of_nonneg_right q_ne_zero_x h_poly_coeff_nonneg.le
      rw [add_mul] at this
      linarith
    nlinarith
  have commutator_in_r : (A * q + c) * |θ| / 2 < 7 * A * (1 - |θ| ^ 2 / 6) := by
    have e1 : (A * q + c) * |θ| / 2 = (A + c / q) * (q * |θ|) / 2 := by field_simp
    have hpos : 0 < A + c / q := by positivity
    have e2 := mul_lt_mul_of_pos_left h_nonneg_product_2 hpos
    have bounded_rational_projection_from_linear_map : (c : ℝ) / q * (2 * π) ≤ A * 7 / 20 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ zero_character_bounded_denominator]; linarith
    have bounded_height_and_index_main_implication := mul_lt_mul_of_pos_left hpi h_poly_coeff_nonneg
    have nonzero_weight_existence_main_implication_chains_2 := mul_le_mul_of_nonneg_left h_theta_sq_bound h_poly_coeff_nonneg.le
    rw [e1]
    linarith
  have hB' : 7 * A * (1 - |θ| ^ 2 / 6) ≤ |B| * (1 - |θ| ^ 2 / 6) :=
    mul_le_mul_of_nonneg_right hB (by linarith)
  have hneg : |θ| * ((A * q + c) * |θ| / 2 - |B| * (1 - |θ| ^ 2 / 6)) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith)
  have h_weight_3 : (A * q + c) * (|θ| ^ 2 / 2) - |B| * |θ| + |B| * (|θ| ^ 3 / 6) =
      |θ| * ((A * q + c) * |θ| / 2 - |B| * (1 - |θ| ^ 2 / 6)) := by ring
  linarith

theorem diophantine_main_existence_exponential_and_computability_lemmas {l z : ℂ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1) {A B C g₀ : ℝ}
    {a b c g κ : ℕ} (ha : 0 < a) (hA : 1 / (a : ℝ) ≤ A) (prod_in_weight_submodule : A ≤ b) (h_extra_bound_3 : |B| ≤ b)
    (hC : |C| ≤ c) (hκ : 1 ≤ κ)
    (l_ne_one : ∀ q : ℕ, 0 < q → 1 / (κ : ℝ) ^ q ≤ ‖l ^ q - 1‖)
    (h_l_zero : ∀ m : ℕ, l ^ m ≠ z → 1 / (κ : ℝ) ^ (m + 1) ≤ ‖l ^ m - z‖)
    (p_j_eq_two_false : (0 < g ∧ 1 / (g : ℝ) ≤ -g₀) ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) (M : ℕ) :
    ∃ m, M ≤ m ∧ m ≤ diophantine_upper_bound M a b c g κ ∧
      (A * m + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀ < 0 := by
  have h_ceil_bound_2 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_poly_coeff_nonneg : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hpi := Real.pi_lt_d2
  have pi_pos_2 := Real.pi_pos
  obtain ⟨ξ, hξ⟩ := unit_circle_exponential_form hl
  obtain ⟨η, hη⟩ := unit_circle_exponential_form hz
  have hz' : z = exp (↑(2 * π * η) * I) := by simpa using hη 1 0
  have norm_nonneg_z : z ≠ 0 := by rintro rfl; simp at hz
  have hw : ∀ (m : ℕ) (t : ℤ), l ^ m / z = exp (↑(2 * π * (m * ξ - t - η)) * I) := by
    intro m t
    rw [hξ m t, hz', ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  set R := M + g * (72 * b + 32 * c) + 16 * κ ^ M + 18 * a * c + 24 with hR
  have h_r_exists_2 : ∀ x y u v w : ℕ, R = x + y + u + v + w → x ≤ R ∧ y ≤ R ∧ u ≤ R ∧ v + w ≤ R := by
    intro x y u v w h; omega
  obtain ⟨h_integral, h_g_le_n_3, h_coeff_5, h_last_component⟩ := h_r_exists_2 _ _ _ _ _ hR
  have hbound : diophantine_upper_bound M a b c g κ = 2 * (8 * κ ^ R) := by
    simp only [diophantine_upper_bound, ← hR]; ring
  have h_nonneg_expression : 0 < κ ^ R := pow_pos (by omega) R
  obtain ⟨p, q, zero_character_bounded_denominator, h_mem_2, hpq, happ⟩ := dirichlet_approximation_exponential_and_computability_lemmas ξ (show 0 < 8 * κ ^ R by omega)
  have obtain_witness_8 : (0 : ℝ) < q := by exact_mod_cast zero_character_bounded_denominator
  have k_div_r_nonneg : (0 : ℝ) < (κ : ℝ) ^ R := by exact_mod_cast h_nonneg_expression
  have period_pair_lattice : R < q := by
    by_contra hle
    have hk : (κ : ℝ) ^ q ≤ (κ : ℝ) ^ R :=
      pow_le_pow_right₀ (by exact_mod_cast hκ) (not_lt.mp hle)
    have h1 : 1 / (κ : ℝ) ^ R ≤ 1 / (κ : ℝ) ^ q :=
      one_div_le_one_div_of_le (by positivity) hk
    have h2 : ‖l ^ q - 1‖ ≤ 2 * π * |q * ξ - p| := by
      rw [hξ q p]
      calc _ ≤ |2 * π * (q * ξ - p)| := exp_minus_one_norm_le_abs _
        _ = _ := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    have h3 : 2 * π * |(q : ℝ) * ξ - p| ≤ 2 * π * (1 / (((8 * κ ^ R : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left happ (by positivity)
    have h4 := (h1.trans (l_ne_one q zero_character_bounded_denominator)).trans (h2.trans h3)
    push_cast at h4
    rw [mul_one_div, div_le_div_iff₀ k_div_r_nonneg (by positivity)] at h4
    nlinarith
  have mem_finset : |(q : ℝ) * ξ - p| < 1 / q := by
    refine happ.trans_lt (one_div_lt_one_div_of_lt obtain_witness_8 ?_)
    have : (q : ℝ) ≤ ((8 * κ ^ R : ℕ) : ℝ) := by exact_mod_cast h_mem_2
    linarith
  rcases p_j_eq_two_false with ⟨hg, hg₀⟩ | ⟨hg₀, hB⟩
  · obtain ⟨m, hm1, exponential_inverse_for_level_two, t, height_eq_one_when_in_ring, height_of_pair_u_one⟩ := three_gap_approximation zero_character_bounded_denominator hpq mem_finset q (η - 1 / q)
    refine ⟨m, by omega, by rw [hbound]; omega, ?_⟩
    rw [hw m t, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    refine trig_polynomial_neg_first_case (q := q) (m := m) h_poly_coeff_nonneg prod_in_weight_submodule h_extra_bound_3 hC hg hg₀ (by omega) (by omega) ?_
    have hx : |(m : ℝ) * ξ - t - η| < 1 / q := by
      refine abs_lt.mpr ⟨by linarith, ?_⟩
      have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
      linarith
    calc |2 * π * ((m : ℝ) * ξ - t - η)| = 2 * π * |(m : ℝ) * ξ - t - η| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
      _ < 2 * π * (1 / q) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = 2 * π / q := by ring
  · have hB0 : B ≠ 0 := by
      rintro rfl
      simp at hB
      linarith
    have hex : ∃ (m : ℕ) (t : ℤ), m < q ∧ B * (m * ξ - t - η) < 0 ∧
        |(m : ℝ) * ξ - t - η| < 2 / q := by
      rcases lt_or_gt_of_ne hB0 with h_polarization | d_pow_d_pos
      · obtain ⟨m, -, exponential_inverse_for_level_two, t, h1, h2⟩ := three_gap_approximation zero_character_bounded_denominator hpq mem_finset 0 η
        exact ⟨m, t, by omega, mul_neg_of_neg_of_pos h_polarization (by linarith),
          abs_lt.mpr ⟨by linarith [show (0 : ℝ) < 2 / q by positivity], by linarith⟩⟩
      · obtain ⟨m, -, exponential_inverse_for_level_two, t, h1, h2⟩ := three_gap_approximation zero_character_bounded_denominator hpq mem_finset 0 (η - 2 / q)
        exact ⟨m, t, by omega, mul_neg_of_pos_of_neg d_pow_d_pos (by linarith),
          abs_lt.mpr ⟨by linarith, by linarith [show (0 : ℝ) < 2 / q by positivity]⟩⟩
    obtain ⟨m, t, integrality_iff_real_cast, h_b_theta_nonneg, hθ⟩ := hex
    set θ : ℝ := 2 * π * (m * ξ - t - η) with h_theta_def
    have h_log_bound : |θ| < 4 * π / q := by
      rw [h_theta_def, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
      calc 2 * π * |(m : ℝ) * ξ - t - η| < 2 * π * (2 / q) :=
            mul_lt_mul_of_pos_left hθ (by positivity)
        _ = 4 * π / q := by ring
    have h_b_theta_eq : B * θ < 0 := by
      rw [h_theta_def, show B * (2 * π * (m * ξ - t - η)) = 2 * π * (B * (m * ξ - t - η)) by ring]
      exact mul_neg_of_pos_of_neg (by positivity) h_b_theta_nonneg
    have complex_sign_to_zmod2 := trig_polynomial_neg_second_case (q := q) ha hA hC hB (by omega) integrality_iff_real_cast h_b_theta_eq h_log_bound
    refine ⟨m, ?_, by rw [hbound]; omega, ?_⟩
    · by_contra hlt
      have hq4 : (4 : ℝ) ≤ q := by
        have : 24 ≤ q := by omega
        exact_mod_cast (show 4 ≤ q by omega)
      have hθπ : |θ| < π := by
        calc |θ| < 4 * π / q := h_log_bound
          _ ≤ π := by rw [div_le_iff₀ obtain_witness_8]; nlinarith
      have h_siegel_exists : θ ≠ 0 := by rintro h; rw [h] at h_b_theta_eq; simp at h_b_theta_eq
      have s_in_open_unit_ball : Real.sin θ ≠ 0 := by
        rcases lt_or_gt_of_ne h_siegel_exists with h | h
        · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by rw [abs_of_neg h] at hθπ; linarith)
          rw [Real.sin_neg] at this
          linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi h (by rw [abs_of_pos h] at hθπ; exact hθπ)).ne'
      have kernel_nonzero : l ^ m ≠ z := by
        intro h
        apply s_in_open_unit_ball
        have := congrArg Complex.im (hw m t)
        rw [h, div_self norm_nonneg_z, exp_ofReal_mul_I_im] at this
        simpa using this.symm
      have hnorm : ‖l ^ m - z‖ ≤ |θ| := by
        have e : l ^ m - z = (l ^ m / z - 1) * z := by field_simp
        rw [e, norm_mul, hz, mul_one, hw m t]
        exact exp_minus_one_norm_le_abs θ
      have h1 := (h_l_zero m kernel_nonzero).trans (hnorm.trans h_log_bound.le)
      have hk : (κ : ℝ) ^ (m + 1) ≤ (κ : ℝ) ^ M :=
        pow_le_pow_right₀ (by exact_mod_cast hκ) (by omega)
      have transition_matrix_existence : (0 : ℝ) < (κ : ℝ) ^ (m + 1) := by positivity
      rw [div_le_div_iff₀ transition_matrix_existence obtain_witness_8] at h1
      have q_in_span_2 : (16 * (κ : ℝ) ^ M) < q := by exact_mod_cast (show 16 * κ ^ M < q by omega)
      nlinarith
    · rw [hw m t, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hg₀, add_zero]
      exact complex_sign_to_zmod2

theorem irrational_rotation_dense {l w : ℂ} (hl : ‖l‖ = 1) (hw : ‖w‖ = 1)
    (hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ‖l ^ m - w‖ < ε := by
  obtain ⟨ξ, hξ⟩ := unit_circle_exponential_form hl
  obtain ⟨η, hη⟩ := unit_circle_exponential_form hw
  have hw' : w = exp (↑(2 * π * η) * I) := by simpa using hη 1 0
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (2 * π / ε)
  have h_q0_ge_one : 1 ≤ q₀ := by
    have : (0 : ℝ) < q₀ := lt_of_le_of_lt (by positivity) hq₀
    exact_mod_cast this
  set f : ℕ → ℝ := fun q => |q * ξ - round ((q : ℝ) * ξ)| with hf
  have h_finrank_nonneg : ∀ q, 0 < q → 0 < f q := by
    intro q hq
    refine abs_pos.mpr fun h => hlr q hq ?_
    rw [hξ q (round ((q : ℝ) * ξ)), h]
    simp
  obtain ⟨q₁, hq₁, exists_orthogonal_nilpotent_element⟩ := (Finset.Icc 1 q₀).exists_min_image f ⟨1, by simp [h_q0_ge_one]⟩
  have hδ : 0 < f q₁ := h_finrank_nonneg q₁ (by simp at hq₁; omega)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨p, q, zero_character_bounded_denominator, h_mem_2, hpq, happ⟩ := dirichlet_approximation_exponential_and_computability_lemmas ξ (show 0 < n + 1 by omega)
  have obtain_witness_8 : (0 : ℝ) < q := by exact_mod_cast zero_character_bounded_denominator
  have h_j_bound_2 : |(q : ℝ) * ξ - p| < f q₁ := by
    refine lt_of_le_of_lt happ (lt_of_le_of_lt ?_ hn)
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_q0_lt_q : q₀ < q := by
    by_contra hle
    have := exists_orthogonal_nilpotent_element q (Finset.mem_Icc.mpr ⟨zero_character_bounded_denominator, not_lt.mp hle⟩)
    have := round_le ((q : ℝ) * ξ) p
    linarith
  have mem_finset : |(q : ℝ) * ξ - p| < 1 / q := by
    refine happ.trans_lt (one_div_lt_one_div_of_lt obtain_witness_8 ?_)
    have : (q : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h_mem_2
    push_cast at this ⊢
    linarith
  obtain ⟨m, -, -, t, h1, h2⟩ := three_gap_approximation zero_character_bounded_denominator hpq mem_finset 0 (η - 1 / q)
  refine ⟨m, ?_⟩
  have hwq : l ^ m / w = Complex.exp (↑(2 * π * (m * ξ - t - η)) * I) := by
    rw [hξ m t, hw', ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have e : l ^ m - w = (l ^ m / w - 1) * w := by field_simp
  rw [e, hwq, norm_mul, hw, mul_one]
  have hx : |(m : ℝ) * ξ - t - η| < 1 / q := by
    refine abs_lt.mpr ⟨by linarith, ?_⟩
    have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
    linarith
  calc ‖Complex.exp (↑(2 * π * ((m : ℝ) * ξ - t - η)) * I) - 1‖ ≤ |2 * π * ((m : ℝ) * ξ - t - η)| :=
        exp_minus_one_norm_le_abs _
    _ = 2 * π * |(m : ℝ) * ξ - t - η| := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    _ < 2 * π * (1 / q) := mul_lt_mul_of_pos_left hx (by positivity)
    _ ≤ 2 * π * (1 / q₀) := by
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_)
          (by positivity)
        exact_mod_cast h_q0_lt_q.le
    _ < ε := by
        have h_q_zero_pos : (0 : ℝ) < q₀ := by exact_mod_cast h_q0_ge_one
        rw [mul_one_div, div_lt_iff₀ h_q_zero_pos]
        rw [div_lt_iff₀ hε] at hq₀
        linarith

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
