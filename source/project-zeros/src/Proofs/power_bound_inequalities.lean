module
public import Mathlib
public import Proofs.dyadic_approximation_existence

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.power_log_inequalities

theorem power_neg_div_le_inv_power {T : ℝ} (analytic_approx : 1 ≤ T) {w_nat_param lie_algebra_map_abbrev n_witness : ℕ} (hd : 1 ≤ lie_algebra_map_abbrev) (h : w_nat_param * (3 * lie_algebra_map_abbrev) ≤ n_witness) :
    T ^ (-((n_witness : ℝ) / (3 * (lie_algebra_map_abbrev : ℝ)))) ≤ (T ^ w_nat_param)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le analytic_approx
  have finrank_bound : (1 : ℝ) ≤ lie_algebra_map_abbrev := by exact_mod_cast hd
  rw [neg_le_neg_iff, le_div_iff₀ (by linarith)]
  have h' : ((w_nat_param * (3 * lie_algebra_map_abbrev) : ℕ) : ℝ) ≤ (n_witness : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem power_le_bound_from_chain {T C Y Λ : ℝ} {a z A : ℕ} (analytic_approx : 1 ≤ T) (valuation_compat_3 : 0 < C) (twisted_period_cond : C ≤ T)
    (hA : a + z + 1 ≤ A) (hY : T ^ A ≤ Y) (hΛ : (T ^ z)⁻¹ * Y / C ≤ Λ) : T ^ a ≤ Λ := by
  have valuation_subring_integral : 0 < T := by linarith
  have hb : 0 < T ^ z := pow_pos valuation_subring_integral z
  have h1 : T ^ a * T ^ z * T ≤ Y := by
    rw [← pow_add, ← pow_succ]; exact (pow_le_pow_right₀ analytic_approx hA).trans hY
  have h2 : T ^ a * T ≤ (T ^ z)⁻¹ * Y := by
    rw [le_inv_mul_iff₀ hb]
    calc T ^ z * (T ^ a * T) = T ^ a * T ^ z * T := by ring
      _ ≤ Y := h1
  have h3 : T ^ a * C ≤ T ^ a * T := mul_le_mul_of_nonneg_left twisted_period_cond (pow_pos valuation_subring_integral a).le
  have h4 : T ^ a ≤ (T ^ z)⁻¹ * Y / C := by rw [le_div_iff₀ valuation_compat_3]; linarith
  exact h4.trans hΛ

theorem multiple_bounds_from_power_condition {T Y N : ℝ} {W m : ℕ} (analytic_approx : 1 ≤ T) (hY : 1 ≤ Y)
    (hN : (2 * Y * T ^ W) ^ (2 * m + 2) ≤ N) :
    (∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → 2 * Y * V ≤ N) ∧ ∀ x : ℝ, x ≤ m → Real.exp x ≤ N := by
  have h_one_le_pow_16 : 1 ≤ T ^ W := one_le_pow₀ analytic_approx
  have tau_lower_bound : (1 : ℝ) ≤ 2 * Y := by linarith
  have hsplit : (2 * Y * T ^ W) ^ (2 * m + 2) = (2 * Y) ^ (2 * m + 2) * (T ^ W) ^ (2 * m + 2) :=
    mul_pow _ _ _
  have h_det_norm_lower_bound : ∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N :=
    fun V hV0 hV => le_trans (by
      rw [hsplit]; exact mul_le_mul (pow_le_pow_right₀ tau_lower_bound (by omega)) hV hV0 (by positivity)) hN
  refine ⟨h_det_norm_lower_bound, fun V hV0 hV => h_det_norm_lower_bound V hV0 (hV.trans (le_self_pow₀ h_one_le_pow_16 (by omega))),
    fun V hV0 hV => ?_, fun x hx => ?_⟩
  · refine le_trans ?_ hN
    rw [hsplit]
    exact mul_le_mul (le_self_pow₀ tau_lower_bound (by omega)) (hV.trans (le_self_pow₀ h_one_le_pow_16 (by omega))) hV0
      (by positivity)
  · have h2 : (2 : ℝ) ≤ 2 * Y * T ^ W := by nlinarith
    refine le_trans ?_ hN
    calc Real.exp x ≤ Real.exp m := Real.exp_le_exp.2 hx
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _

theorem log_product_bound_power_log_inequalities {m0 v q T r ℓ : ℝ} {k a : ℕ} (hm0 : 1 ≤ m0) (cons_le_sum_pairs : 0 < v) (boolean_component_weight : v ≤ 2 * T ^ a)
    (hk : (2 : ℝ) ^ k ≤ 4 * (T ^ a * q ^ r)) (hq : 0 < q) (valuation_subring_integral : 0 < T)
    (z_sub_x_ne_zero : Real.log (8 * m0) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    Real.log (m0 * 2 ^ k * v) ≤ r * Real.log q + (2 * a + 3) * ℓ := by
  have hrp : 0 < q ^ r := Real.rpow_pos_of_pos hq r
  have hpos : 0 < m0 * 2 ^ k * v := mul_pos (mul_pos (by linarith) (by positivity)) cons_le_sum_pairs
  have h_m_bound_3 : (8 * m0 : ℝ) ≠ 0 := (mul_pos (by norm_num) (by linarith)).ne'
  have hle : m0 * 2 ^ k * v ≤ 8 * m0 * T ^ (2 * a) * q ^ r := by
    calc m0 * 2 ^ k * v ≤ m0 * (4 * (T ^ a * q ^ r)) * (2 * T ^ a) := by
          have h_last_4 : 0 ≤ m0 := by linarith
          gcongr
      _ = _ := by ring
  have hR : Real.log (8 * m0 * T ^ (2 * a) * q ^ r) =
      Real.log (8 * m0) + (2 * a) * Real.log T + r * Real.log q := by
    rw [Real.log_mul (mul_ne_zero h_m_bound_3 (pow_pos valuation_subring_integral _).ne') hrp.ne', Real.log_mul h_m_bound_3 (pow_pos valuation_subring_integral _).ne',
      Real.log_pow, Real.log_rpow hq]
    push_cast; ring
  have nonvanishing_log_representation := (Real.log_le_log hpos hle).trans_eq hR
  have nonneg_l : 0 ≤ ℓ := (Real.log_nonneg (by linarith)).trans z_sub_x_ne_zero
  have h_case : (2 * a : ℝ) * Real.log T ≤ (2 * a) * ℓ := mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

theorem log_b_pow6_ceil_S20_bound {N A Z X ℓ m : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (one_point_weighted_sum_probabilistic_independence_bounds : 0 < Z) (hX : 1 ≤ X)
    (hNX : N ≤ 4 * Z * X) (h_log_4z_le_l : Real.log (4 * Z) ≤ ℓ) (h_log_x_bound : Real.log X ≤ (2 * m + 2) * ℓ)
    (h_a_le_a_mul : Real.log A ≤ (2 * m + 1) * ℓ + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) (hm : 1 ≤ m) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  rw [Real.log_mul hN.ne' hA.ne']
  have h1 : Real.log N ≤ Real.log (4 * Z) + Real.log X := by
    rw [← Real.log_mul (mul_pos (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds).ne' (by linarith : (0 : ℝ) < X).ne']
    exact Real.log_le_log hN hNX
  have h5 : 4 * m + 2 * a + 7 ≤ m * ℓ := by
    have := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ m)
    have ha : (0 : ℝ) ≤ a := by positivity
    nlinarith
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ ℓ)
  nlinarith

theorem power_bounds_from_q_bound {m q : ℝ} {B : ℕ} (hm : 4 ≤ m) (integral_valued_implies_bounded_denominator : 1 ≤ q) (hq : q ≤ m ^ (2 * B)) :
    m ^ 4 ≤ (q * m ^ 2) ^ 2 ∧ 4 * (q * m ^ 2) ^ 2 ≤ m ^ (4 * B + 5) := by
  have hm0 : 0 ≤ m := by linarith
  have hqm : 0 ≤ q * m ^ 2 := mul_nonneg (by linarith) (by positivity)
  constructor
  · have h1 : m ^ 2 ≤ q * m ^ 2 := le_mul_of_one_le_left (by positivity) integral_valued_implies_bounded_denominator
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  · have h1 : q * m ^ 2 ≤ m ^ (2 * B + 2) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right hq (by positivity)
    have h2 := pow_le_pow_left₀ hqm h1 2
    have h3 : (m ^ (2 * B + 2)) ^ 2 * m = m ^ (4 * B + 5) := by ring
    have h4 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (m ^ (2 * B + 2)) ^ 2)
    nlinarith

theorem E_and_K_le_T_from_power_bounds {m T q E K : ℝ} {B c c' : ℕ} (hm : 200 ≤ m) (zero_character_bounded_denominator : 0 < q) (hq : q ≤ m ^ (2 * B))
    (analytic_approx : m ^ (c + 2 * B + 3) ≤ T) (iterated_tower_bounds_2 : m ^ (c' + 2 * B + 2) ≤ T)
    (hE : E ≤ 8 * m ^ (c + 2) * q) (hK : K ≤ 100 * m ^ (c' + 1) * Real.log q) : E ≤ T ∧ K ≤ T := by
  have hm0 : 0 < m := by linarith
  constructor
  · have h1 : 8 * m ^ (c + 2) * q ≤ 8 * m ^ (c + 2) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ m) (pow_pos hm0 (c + 2 + 2 * B)).le
    have h3 : 8 * m ^ (c + 2) * m ^ (2 * B) = 8 * m ^ (c + 2 + 2 * B) := by ring
    have h4 : m * m ^ (c + 2 + 2 * B) = m ^ (c + 2 * B + 3) := by ring
    linarith
  · have hl : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos zero_character_bounded_denominator]
    have h1 : 100 * m ^ (c' + 1) * Real.log q ≤ 100 * m ^ (c' + 1) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left (hl.trans hq) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (100 : ℝ) ≤ m) (pow_pos hm0 (c' + 1 + 2 * B)).le
    have h3 : 100 * m ^ (c' + 1) * m ^ (2 * B) = 100 * m ^ (c' + 1 + 2 * B) := by ring
    have h4 : m * m ^ (c' + 1 + 2 * B) = m ^ (c' + 2 * B + 2) := by ring
    linarith

theorem four_m_sq_le_m_pow_four {m : ℝ} (hm : 4 ≤ m) : 4 * m * m ≤ m ^ 4 := by
  have h1 : (4 : ℝ) ≤ m * m := by nlinarith
  nlinarith

theorem m_l_sq_le_m_cube {m ℓ : ℝ} (nonneg_l : 0 ≤ ℓ) (hℓ : ℓ ≤ m) : m * ℓ ^ 2 ≤ m ^ 3 := by
  have := pow_le_pow_left₀ nonneg_l hℓ 2
  nlinarith

theorem x_le_Z_via_bounds {m ℓ x Z : ℝ} (hm : 4 ≤ m) (hℓ : ℓ ≤ m) (hx : x ≤ (2 * m + 2) * ℓ)
    (one_point_weighted_sum_probabilistic_independence_bounds : m ^ 4 ≤ Z) : x ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ 2 * m + 2)
  have h2 : (2 * m + 2) * m ≤ 4 * m * m := by nlinarith
  linarith [four_m_sq_le_m_pow_four hm]

theorem linear_pi_bound {m β E T : ℝ} {B c : ℕ} (hm : 4 ≤ m) (hβ : 0 ≤ β) (h_e_eq_zero : 0 ≤ E)
    (hE : E ≤ 2 * m ^ (2 * B)) (hT : m ^ (2 * B + c + 3) ≤ T) :
    2 * (m ^ 2 * (β * E * m ^ c)) ≤ β * T := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ^ 2 * (E * m ^ c) ≤ m ^ 2 * (2 * m ^ (2 * B) * m ^ c) := by gcongr
  have h2 : 2 * (m ^ 2 * (2 * m ^ (2 * B) * m ^ c)) = 4 * m ^ (2 * B + c + 2) := by ring
  have h3 := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 (2 * B + c + 2))
  have h4 : m * m ^ (2 * B + c + 2) = m ^ (2 * B + c + 3) := by ring
  have h5 : 2 * (m ^ 2 * (E * m ^ c)) ≤ T := by linarith
  calc 2 * (m ^ 2 * (β * E * m ^ c)) = β * (2 * (m ^ 2 * (E * m ^ c))) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left h5 hβ

theorem exists_monotone_sequence_bound {T q ℓ d : ℝ} {a N₀ m₀ : ℕ} (hd : 1 ≤ d) (analytic_approx : 1 ≤ T) (integral_valued_implies_bounded_denominator : 1 ≤ q) (hm₀ : 1 ≤ m₀)
    (hN₀ : 0 < N₀) (z_sub_x_ne_zero : Real.log (8 * (m₀ : ℝ)) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    ∃ (e : ℕ → ℕ) (v₁ : ℕ) (bounding_function_computation_height_and_lattice_definitions : ℕ → ℕ), v₁ = ⌈T ^ a⌉₊ ∧ (∀ n : ℕ, bounding_function_computation_height_and_lattice_definitions n = m₀ * N₀ * 2 ^ e n * v₁) ∧
      (∀ n : ℕ, 0 < bounding_function_computation_height_and_lattice_definitions n) ∧ (∀ n : ℕ, T ^ a * q ^ (((n : ℝ) + 1) / d) ≤ 2 ^ e n) ∧ Monotone e ∧
      (∀ n : ℕ, Real.log ((m₀ : ℝ) * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q / d + (2 * a + 3) * ℓ) ∧
      (∀ n : ℕ, (N₀ : ℝ) ≤ bounding_function_computation_height_and_lattice_definitions n) ∧ ∀ n : ℕ, (bounding_function_computation_height_and_lattice_definitions n : ℝ) = N₀ * ((m₀ : ℝ) * 2 ^ e n * v₁) := by
  have valuation_subring_integral : 0 < T := by linarith
  have zero_character_bounded_denominator : 0 < q := by linarith
  obtain ⟨e, h_extra_condition_3, he⟩ := dyadic_approximation.exists_dyadic_approximation (fun n => T ^ a * q ^ (((n : ℝ) + 1) / d))
    (fun n => one_le_mul_of_one_le_of_one_le (one_le_pow₀ analytic_approx) (Real.one_le_rpow integral_valued_implies_bounded_denominator (by positivity)))
    (fun i j h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le integral_valued_implies_bounded_denominator (by gcongr))
      (pow_pos valuation_subring_integral a).le)
  have hv1 : 1 ≤ ⌈T ^ a⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (pow_pos valuation_subring_integral a)).ne'
  have h_approximation_8 : (⌈T ^ a⌉₊ : ℝ) ≤ 2 * T ^ a := by
    have := Nat.ceil_lt_add_one (pow_pos valuation_subring_integral a).le; linarith [one_le_pow₀ (n := a) analytic_approx]
  have h_one_le_m0 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hN : ∀ n, N₀ ≤ m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊ := fun n =>
    calc N₀ = 1 * N₀ * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm₀ le_rfl) Nat.one_le_two_pow) hv1
  refine ⟨e, _, fun n => m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊, rfl, fun n => rfl,
    fun n => lt_of_lt_of_le hN₀ (hN n), fun n => (he n).1, h_extra_condition_3, fun n => ?_,
    fun n => by exact_mod_cast hN n, fun n => by push_cast; ring⟩
  have h := log_product_bound_power_log_inequalities h_one_le_m0 (by exact_mod_cast hv1) h_approximation_8 (he n).2 zero_character_bounded_denominator valuation_subring_integral z_sub_x_ne_zero hT
  rw [div_mul_eq_mul_div] at h
  exact h

theorem power_product_bounds {T Y term_aelunw : ℝ} {W nested_bool_fin_sum_type : ℕ} (hT : 2 ≤ T) (h_r_bound_le_qy : 1 ≤ Y) (hY : Y ≤ T ^ term_aelunw)
    (hBt : term_aelunw ≤ nested_bool_fin_sum_type) : 0 < 2 * Y * T ^ W ∧ 2 * Y * T ^ W ≤ T ^ (nested_bool_fin_sum_type + 1 + W) ∧ 2 * Y ≤ 2 * Y * T ^ W := by
  have analytic_approx : 1 ≤ T := by linarith
  have h_kernel_bound : 1 ≤ T ^ W := one_le_pow₀ analytic_approx
  have h_y_b : Y ≤ T ^ nested_bool_fin_sum_type := by
    have h := Real.rpow_le_rpow_of_exponent_le analytic_approx hBt
    rw [Real.rpow_natCast] at h
    exact hY.trans h
  refine ⟨mul_pos (by linarith) (by positivity), ?_, le_mul_of_one_le_right (by linarith) h_kernel_bound⟩
  calc 2 * Y * T ^ W ≤ T * T ^ nested_bool_fin_sum_type * T ^ W := by gcongr
    _ = T ^ (nested_bool_fin_sum_type + 1 + W) := by ring

theorem two_mx_le_T {m x T : ℝ} (hm : 2 ≤ m) (hx : x ≤ m) (hT : m ^ 3 ≤ T) : 2 * m * x ≤ T := by
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * m)
  have h2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ m * m)
  have h3 : m * m * m = m ^ 3 := by ring
  linarith

theorem log_NA_le_m_l_sq {N A Z X ℓ m d lq M : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (one_point_weighted_sum_probabilistic_independence_bounds : 0 < Z) (hX : 1 ≤ X)
    (hd : 1 ≤ d) (hNX : N ≤ 4 * Z * X) (h_intro_2 : 4 * Z ≤ M) (hM : Real.log M ≤ ℓ)
    (h_log_x_bound : Real.log X ≤ (2 * m + 2) * ℓ) (h_log_pos_6 : 0 ≤ lq) (hlq : lq ≤ ℓ) (hm : 1 ≤ m)
    (h_a_le_a_mul : Real.log A ≤ (2 * m + 1) * lq / d + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  have h2 : Real.log (4 * Z) ≤ ℓ := (Real.log_le_log (by linarith) h_intro_2).trans hM
  have h4 : (2 * m + 1) * lq / d ≤ (2 * m + 1) * ℓ :=
    (div_le_self (mul_nonneg (by linarith) h_log_pos_6) hd).trans (mul_le_mul_of_nonneg_left hlq (by linarith))
  exact log_b_pow6_ceil_S20_bound hN hA one_point_weighted_sum_probabilistic_independence_bounds hX hNX h2 h_log_x_bound (by linarith) hℓ hm

end additive_combinatorics_sieve.Field.field_galois_approximation.power_log_inequalities
