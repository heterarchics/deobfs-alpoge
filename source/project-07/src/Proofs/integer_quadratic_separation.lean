module
public import Proofs.lipschitz_derivative_bounds
public import Proofs.cubic_lower_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace test_matrix_bilinear_expansion

theorem distinct_integers_separated {x y : ℤ} (h : x ≠ y) : (1 : ℝ) ≤ |(x : ℝ) - y| := by
  have h' : (1 : ℤ) ≤ |x - y| := Int.one_le_abs (sub_ne_zero.mpr h)
  have h'' : (1 : ℝ) ≤ ((|x - y| : ℤ) : ℝ) := by exact_mod_cast h'
  simpa using h''

theorem quadratic_coefficient_bound_test_matrix_bilinear_expansion {q₀ q₁ q₂ a b X : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hab : 1 ≤ |a - b|)
    (h₀ : |q₀| ≤ X) (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X)
    (h₂ : |q₀ + q₁ * b + q₂ * b ^ 2| ≤ |b| * X) : |q₂| ≤ 3 * X := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have corollary_Q : b ≠ 0 := by rintro rfl; norm_num at hb
  have h_mul_eq_one_2 : a - b ≠ 0 := by intro h; rw [h] at hab; norm_num at hab
  have h_ne_zero_8 : b - a ≠ 0 := by intro h; apply h_mul_eq_one_2; linarith
  have fiber_product_construction : q₂ = q₀ / (a * b) + (q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b)) +
      (q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a)) := by
    field_simp
    ring
  have t₀ : |q₀ / (a * b)| ≤ X := by
    rw [abs_div, abs_mul]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)).trans h₀
  have t₁ : |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| ≤ X := by
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hab (mul_nonneg hX (abs_nonneg a))
    linarith
  have t₂ : |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| ≤ X := by
    have hba : 1 ≤ |b - a| := by rwa [abs_sub_comm]
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hba (mul_nonneg hX (abs_nonneg b))
    linarith
  rw [fiber_product_construction]
  calc _ ≤ |q₀ / (a * b)| + |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| +
        |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| := abs_add_three _ _ _
    _ ≤ 3 * X := by linarith

theorem linear_coefficient_bound {q₀ q₁ q₂ a X : ℝ} (ha : 1 ≤ |a|) (h₀ : |q₀| ≤ X)
    (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X) : |q₁| ≤ 2 * X + |q₂| * |a| := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have fiber_product_construction : q₁ * a = (q₀ + q₁ * a + q₂ * a ^ 2) - q₀ - q₂ * a ^ 2 := by ring
  have h : |q₁| * |a| ≤ |a| * X + X + |q₂| * |a| ^ 2 := by
    rw [← abs_mul, fiber_product_construction]
    calc _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2 - q₀| + |q₂ * a ^ 2| := abs_sub _ _
      _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2| + |q₀| + |q₂ * a ^ 2| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_pow]; linarith
  have ha0 : 0 < |a| := by linarith
  have h_analytic_at : X ≤ |a| * X := le_mul_of_one_le_left hX ha
  have h' : |q₁| * |a| ≤ (2 * X + |q₂| * |a|) * |a| := by nlinarith
  exact le_of_mul_le_mul_right h' ha0

theorem taylor_remainder_bound_test_matrix_bilinear_expansion {γ : ℕ → ℕ → ℝ} (hγ : weighted_degree_bound_test_matrix_bilinear_expansion γ 48) {r e : ℝ} (he : 0 < e) (K₂ : ℝ)
    (hK₂ : 1 ≤ K₂) : ∃ field_data : ℝ, 0 ≤ field_data ∧ ∀ s u₀ v₀ a b : ℝ, 1 ≤ s → sandwich_condition e s u₀ v₀ →
      |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u₀ v₀| ≤ s ^ 27 →
      |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 → 1 ≤ |a| → |a| ≤ s ^ 12 →
      |b| ≤ K₂ * |a| * s ^ 6 →
      |partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 1 0 u₀ v₀ * a + partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 0 1 u₀ v₀ * b| ≤
        field_data * a ^ 2 * s ^ 30 := by
  have hW : weighted_degree_bound_test_matrix_bilinear_expansion (test_matrix_r r + γ) 54 := (test_matrix_weighted_degree_bound_54 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  set C : ℝ := 20 * norm_sum_coefficients (test_matrix_r r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 with hC
  have valuation_compat_3 : 0 ≤ C := by have := norm_nonneg_test_matrix_bilinear_expansion (test_matrix_r r + γ); positivity
  refine ⟨C + 2, by linarith, ?_⟩
  intro s u₀ v₀ a b hs height_product_bound_height_invariance_and_dependence h0 h1 imaginary_part_inequality ha hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at imaginary_part_inequality
  have h_a_pos : 0 < |a| := by linarith
  obtain ⟨hu, boolean_component_weight⟩ := height_product_bound_height_invariance_and_dependence.bounded_by_card_product he hs
  have hm : |b / a| ≤ K₂ * s ^ 6 := by
    rw [abs_div, div_le_iff₀ h_a_pos]
    linarith
  have key := shifted_base_approximation_error hW (N := 2) (by norm_num) hK hK₂ hs hu boolean_component_weight hm ha
  rw [truncated_expansion_at_two, div_mul_cancel₀ b ha0] at key
  norm_num at key
  have h_linear_map_3 :
      (partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 1 0 u₀ v₀
          + partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 0 1 u₀ v₀ * (b / a)) * a
        = partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 1 0 u₀ v₀ * a
          + partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r + γ) 0 1 u₀ v₀ * b := by
    field_simp
  rw [h_linear_map_3] at key
  have hCe : 20 * norm_sum_coefficients (test_matrix_r r + γ) * (1 + e⁻¹) ^ 7 * K₂ ^ 3 = C := by rw [hC, one_div]
  rw [hCe] at key
  have main_implication_one_holds_number_theoretic_transfer : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
  have h_s_pow_27_le_a_sq_s_pow_30 : s ^ 27 ≤ a ^ 2 * s ^ 30 := by
    calc s ^ 27 ≤ s ^ 30 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ a ^ 2 * s ^ 30 := le_mul_of_one_le_left (by positivity) main_implication_one_holds_number_theoretic_transfer
  rw [abs_le] at key h0 h1 ⊢
  constructor <;> nlinarith [key.1, key.2, h0.1, h0.2, h1.1, h1.2]

theorem determinant_small {a a' b b' h_det_var h_sixth_coeff field_data c s r e : ℝ} (hs : 0 < s) (h_def_7 : 0 ≤ field_data)
    (hasFDeriv_re_of_hasDerivAt : 0 < r * e ^ 2) (h₁ : |h_det_var * a + h_sixth_coeff * b| ≤ field_data * a ^ 2 * s ^ 30)
    (h₂ : |h_det_var * a' + h_sixth_coeff * b'| ≤ field_data * a' ^ 2 * s ^ 30) (hT : r * e ^ 2 * s ^ 36 ≤ |h_sixth_coeff|)
    (ha : |a| ≤ c * s ^ 2) (ha' : |a'| ≤ c * s ^ 2) (hc : 2 * field_data * c ^ 3 ≤ r * e ^ 2 / 2) :
    |a * b' - a' * b| ≤ 1 / 2 := by
  have det_bound_divisibility : (a * b' - a' * b) * h_sixth_coeff =
      a * (h_det_var * a' + h_sixth_coeff * b') - a' * (h_det_var * a + h_sixth_coeff * b) := by ring
  have decomp_vanishing : 0 ≤ c * s ^ 2 := (abs_nonneg a).trans ha
  have e₁ : a' ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a']; gcongr
  have e₂ : a ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a]; gcongr
  have a_prime_cubic_bound : |a| * a' ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a| * a' ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have h_abs_a_bound : |a'| * a ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a'| * a ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have k₁ : |a * b' - a' * b| * |h_sixth_coeff| ≤ 2 * field_data * c ^ 3 * s ^ 36 := by
    rw [← abs_mul, det_bound_divisibility]
    calc _ ≤ |a * (h_det_var * a' + h_sixth_coeff * b')| + |a' * (h_det_var * a + h_sixth_coeff * b)| := abs_sub _ _
      _ ≤ |a| * (field_data * a' ^ 2 * s ^ 30) + |a'| * (field_data * a ^ 2 * s ^ 30) := by
          rw [abs_mul, abs_mul]; gcongr
      _ = field_data * s ^ 30 * (|a| * a' ^ 2 + |a'| * a ^ 2) := by ring
      _ ≤ field_data * s ^ 30 * (c ^ 3 * s ^ 6 + c ^ 3 * s ^ 6) := by gcongr
      _ = 2 * field_data * c ^ 3 * s ^ 36 := by ring
  have k₂ : |a * b' - a' * b| * (r * e ^ 2 * s ^ 36) ≤ (1 / 2) * (r * e ^ 2 * s ^ 36) := by
    calc _ ≤ |a * b' - a' * b| * |h_sixth_coeff| := by gcongr
      _ ≤ 2 * field_data * c ^ 3 * s ^ 36 := k₁
      _ ≤ (r * e ^ 2 / 2) * s ^ 36 := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right k₂ (by positivity)

theorem polynomial_coefficients_from_approximations {H₀ H₁ H₂ p₁ p₂ a a' c s C₃ : ℝ} (hs : 1 ≤ s) (hc1 : c ≤ 1) (nd_coeff_result : 0 ≤ C₃)
    (imaginary_part_inequality : 1 ≤ |a|) (h_submodule_base_ge_one : 1 ≤ |a'|) (h_idempotent_4 : 1 ≤ |a - a'|) (ha : |a| ≤ c * s ^ 2)
    (ha' : |a'| ≤ c * s ^ 2) (h₀ : |H₀| ≤ s ^ 27) (h₁ : |H₁| ≤ s ^ 27) (h₂ : |H₂| ≤ s ^ 27)
    (j₁ : |H₁ - (H₀ + p₁ * a + p₂ * a ^ 2)| ≤ C₃ * |a| ^ 3 * s ^ 18)
    (j₂ : |H₂ - (H₀ + p₁ * a' + p₂ * a' ^ 2)| ≤ C₃ * |a'| ^ 3 * s ^ 18)
    (h_degree_triple_prop : 5 * (1 + C₃) ≤ s) : |p₁| ≤ s ^ 33 ∧ |p₂| ≤ 3 * ((1 + C₃) * s ^ 27) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = s ^ 27 + C₃ * s ^ 22 := ⟨_, rfl⟩
  have hq : ∀ t H : ℝ, 1 ≤ |t| → |t| ≤ c * s ^ 2 → |H| ≤ s ^ 27 →
      |H - (H₀ + p₁ * t + p₂ * t ^ 2)| ≤ C₃ * |t| ^ 3 * s ^ 18 →
      |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |t| * X := by
    intro t H height_eq_one_when_in_ring ht hH hj
    have height_one_spectrum_of_maximal : |t| ^ 2 ≤ s ^ 4 := by
      calc |t| ^ 2 ≤ (c * s ^ 2) ^ 2 := by gcongr
        _ ≤ (1 * s ^ 2) ^ 2 := by gcongr; linarith [abs_nonneg t]
        _ = s ^ 4 := by ring
    have hQ : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ s ^ 27 + C₃ * |t| ^ 3 * s ^ 18 := by
      have := abs_sub_abs_le_abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
      rw [sub_sub_cancel] at this
      have h' : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |H| + |H - (H₀ + p₁ * t + p₂ * t ^ 2)| := by
        have := abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
        rwa [sub_sub_cancel] at this
      linarith
    have hst : s ^ 27 ≤ |t| * s ^ 27 := le_mul_of_one_le_left (by positivity) height_eq_one_when_in_ring
    have hC : C₃ * |t| ^ 3 * s ^ 18 ≤ |t| * (C₃ * s ^ 22) := by
      calc C₃ * |t| ^ 3 * s ^ 18 = |t| * (C₃ * |t| ^ 2 * s ^ 18) := by ring
        _ ≤ |t| * (C₃ * s ^ 4 * s ^ 18) := by gcongr
        _ = |t| * (C₃ * s ^ 22) := by ring
    rw [hX]
    nlinarith
  have hq₁ := hq a H₁ imaginary_part_inequality ha h₁ j₁
  have hq₂ := hq a' H₂ h_submodule_base_ge_one ha' h₂ j₂
  have h_log_height_nonneg_2 : |H₀| ≤ X := by
    have : 0 ≤ C₃ * s ^ 22 := by positivity
    linarith
  have hp₂ : |p₂| ≤ 3 * X := quadratic_coefficient_bound_test_matrix_bilinear_expansion imaginary_part_inequality h_submodule_base_ge_one h_idempotent_4 h_log_height_nonneg_2 hq₁ hq₂
  have hp₁ : |p₁| ≤ 2 * X + |p₂| * |a| := linear_coefficient_bound imaginary_part_inequality h_log_height_nonneg_2 hq₁
  have hXs : X ≤ (1 + C₃) * s ^ 27 := by
    have : s ^ 22 ≤ s ^ 27 := pow_le_pow_right₀ hs (by norm_num)
    have : C₃ * s ^ 22 ≤ C₃ * s ^ 27 := by gcongr
    linarith
  have mono_exponent_proof : 0 ≤ X := (abs_nonneg _).trans h_log_height_nonneg_2
  refine ⟨?_, by linarith⟩
  have h_matroid_closure : s ≤ s ^ 4 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hac : |a| ≤ s ^ 2 := by
    calc |a| ≤ c * s ^ 2 := ha
      _ ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
  have hX1 : X ≤ X * s ^ 2 := le_mul_of_one_le_right mono_exponent_proof (one_le_pow₀ hs)
  have hpa : |p₂| * |a| ≤ 3 * X * s ^ 2 := by
    calc |p₂| * |a| ≤ (3 * X) * s ^ 2 := by gcongr
      _ = 3 * X * s ^ 2 := by ring
  calc |p₁| ≤ 5 * X * s ^ 2 := by linarith
    _ ≤ 5 * ((1 + C₃) * s ^ 27) * s ^ 2 := by gcongr
    _ = (5 * (1 + C₃)) * s ^ 29 := by ring
    _ ≤ s ^ 4 * s ^ 29 := by gcongr; linarith
    _ = s ^ 33 := by ring

theorem no_three_integer_solutions {γ : ℕ → ℕ → ℝ} (hγ : weighted_degree_bound_test_matrix_bilinear_expansion γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ s u₀ v₀ a b a' b' : ℝ, s₀ ≤ s →
      sandwich_condition e s u₀ v₀ → sandwich_condition e s (u₀ + a) (v₀ + b) → sandwich_condition e s (u₀ + a') (v₀ + b') →
      |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u₀ v₀| ≤ s ^ 27 →
      |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 →
      |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) (u₀ + a') (v₀ + b')| ≤ s ^ 27 →
      1 ≤ |a| → 1 ≤ |a'| → 1 ≤ |a - a'| → |a| ≤ c * s ^ 2 → |a'| ≤ c * s ^ 2 →
      (|a * b' - a' * b| ≤ 1 / 2 → a * b' - a' * b = 0) → False := by
  obtain ⟨K₂, s₁, hK₂, hs₁, eventually_near_zero_2⟩ := lipschitz_bound_on_level_set hγ hr he
  obtain ⟨s₃, hs₃, h_forall_k_j⟩ := derivative_lower_bound hγ hr he
  obtain ⟨field_data, h_def_7, h_linear_map_3⟩ := taylor_remainder_bound_test_matrix_bilinear_expansion hγ (r := r) he K₂ hK₂
  obtain ⟨κ, s₄, hκ, hs₄, h_base_ideal_le_p⟩ := existence_of_lower_bound_for_shifted_form hγ hr he
  have hW : weighted_degree_bound_test_matrix_bilinear_expansion (test_matrix_r r + γ) 54 := (test_matrix_weighted_degree_bound_54 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  obtain ⟨C₃, nd_coeff_result⟩ : ∃ C : ℝ, C = 20 * norm_sum_coefficients (test_matrix_r r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 :=
    ⟨_, rfl⟩
  have h_c3_nonneg : 0 ≤ C₃ := by rw [nd_coeff_result]; have := norm_nonneg_test_matrix_bilinear_expansion (test_matrix_r r + γ); positivity
  have hasFDeriv_re_of_hasDerivAt : 0 < r * e ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (r * e ^ 2 / (4 * (field_data + 1))) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have norm_inv_two_complex_le_one : c ≤ r * e ^ 2 / (4 * (field_data + 1)) := hc ▸ min_le_right _ _
  have hc3 : 2 * field_data * c ^ 3 ≤ r * e ^ 2 / 2 := by
    have h4 : 4 * (field_data + 1) * c ≤ r * e ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at norm_inv_two_complex_le_one; linarith
    have : c ^ 3 ≤ c := by
      calc c ^ 3 ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 (by norm_num)
        _ = c := pow_one c
    calc 2 * field_data * c ^ 3 ≤ 2 * field_data * c := by gcongr
      _ ≤ 2 * (field_data + 1) * c := by gcongr; linarith
      _ = (4 * (field_data + 1) * c) / 2 := by ring
      _ ≤ r * e ^ 2 / 2 := by gcongr
  have h3 : 0 ≤ 3 * (1 + C₃) / κ := by positivity
  refine ⟨c, 1 + s₁ + s₃ + s₄ + 3 * (1 + C₃) / κ + 5 * (1 + C₃), hc0, by linarith, ?_⟩
  intro s u₀ v₀ a b a' b' hs hb₀ hb₁ hb₂ hv₀ hv₁ hv₂ imaginary_part_inequality h_submodule_base_ge_one h_idempotent_4 ha ha' hD
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hcs : c * s ^ 2 ≤ s ^ 12 := by
    calc c * s ^ 2 ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
      _ ≤ s ^ 12 := pow_le_pow_right₀ hs1 (by norm_num)
  obtain ⟨hu, boolean_component_weight⟩ := hb₀.bounded_by_card_product he hs1
  have quadratic_form_bound_by_rank : |b| ≤ K₂ * |a| * s ^ 6 := by
    have := eventually_near_zero_2 s u₀ v₀ (u₀ + a) (v₀ + b) (by linarith) hb₀ hb₁ hv₀ hv₁ (by simpa using imaginary_part_inequality)
      (by simpa using ha.trans hcs)
    simpa using this
  have height_ineq_bound : |b'| ≤ K₂ * |a'| * s ^ 6 := by
    have := eventually_near_zero_2 s u₀ v₀ (u₀ + a') (v₀ + b') (by linarith) hb₀ hb₂ hv₀ hv₂ (by simpa using h_submodule_base_ge_one)
      (by simpa using ha'.trans hcs)
    simpa using this
  have hl₁ := h_linear_map_3 s u₀ v₀ a b hs1 hb₀ hv₀ hv₁ imaginary_part_inequality (ha.trans hcs) quadratic_form_bound_by_rank
  have hl₂ := h_linear_map_3 s u₀ v₀ a' b' hs1 hb₀ hv₀ hv₂ h_submodule_base_ge_one (ha'.trans hcs) height_ineq_bound
  have hT := h_forall_k_j s u₀ v₀ (by linarith) hb₀ hv₀
  have hD0 : a * b' - a' * b = 0 := hD (determinant_small hs0 h_def_7 hasFDeriv_re_of_hasDerivAt hl₁ hl₂ hT ha ha' hc3)
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at imaginary_part_inequality
  have h_a_pos : 0 < |a| := by linarith
  obtain ⟨m, m_def⟩ : ∃ m : ℝ, m = b / a := ⟨_, rfl⟩
  have hmb : m * a = b := by rw [m_def]; exact div_mul_cancel₀ b ha0
  have max_bounded : m * a' = b' := by
    rw [m_def, div_mul_eq_mul_div, div_eq_iff ha0]; linarith
  have hm : |m| ≤ K₂ * s ^ 6 := by
    rw [m_def, abs_div, div_le_iff₀ h_a_pos]; linarith
  have j₁ := shifted_base_approximation_error hW (N := 3) (by norm_num) hK hK₂ hs1 hu boolean_component_weight hm (ha.trans hcs)
  have j₂ := shifted_base_approximation_error hW (N := 3) (by norm_num) hK hK₂ hs1 hu boolean_component_weight hm (ha'.trans hcs)
  rw [truncated_expansion_at_three, hmb, ← nd_coeff_result] at j₁
  rw [truncated_expansion_at_three, max_bounded, ← nd_coeff_result] at j₂
  obtain ⟨hp₁, hp₂⟩ := polynomial_coefficients_from_approximations hs1 hc1 h_c3_nonneg imaginary_part_inequality h_submodule_base_ge_one h_idempotent_4 ha ha' hv₀ hv₁ hv₂ j₁ j₂
    (by linarith)
  have hκs := h_base_ideal_le_p s u₀ v₀ m (by linarith) hb₀ hv₀ hp₁
  have h_unit_valuation : 3 * (1 + C₃) / κ < s ^ 3 := by
    have : s ≤ s ^ 3 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
    linarith
  rw [div_lt_iff₀ hκ] at h_unit_valuation
  have : 3 * ((1 + C₃) * s ^ 27) < κ * s ^ 30 := by
    calc 3 * ((1 + C₃) * s ^ 27) = 3 * (1 + C₃) * s ^ 27 := by ring
      _ < s ^ 3 * κ * s ^ 27 := by gcongr
      _ = κ * s ^ 30 := by ring
  linarith

theorem integer_determinant_zero (x₁ y₁ x₂ y₂ : ℤ) (h : |(x₁ : ℝ) * y₂ - x₂ * y₁| ≤ 1 / 2) :
    (x₁ : ℝ) * y₂ - x₂ * y₁ = 0 := by
  have hc : ((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ) = (x₁ : ℝ) * y₂ - x₂ * y₁ := by push_cast; ring
  rw [← hc] at h ⊢
  by_contra kernel_nonzero
  have h0 : x₁ * y₂ - x₂ * y₁ ≠ 0 := by exact_mod_cast kernel_nonzero
  have h1 : (1 : ℝ) ≤ |((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  linarith

end test_matrix_bilinear_expansion

open test_matrix_bilinear_expansion in
theorem nonvanishing_on_lattice_proof : nonvanishing_on_lattice := by
  intro g r e hr he hg
  obtain ⟨c, s₀, hc, hs₀, H⟩ := no_three_integer_solutions (support_bound_implies_degree_bound hg) (r := (r : ℝ)) (by exact_mod_cast hr) he
  refine ⟨c, s₀ ^ 12, hc, fun Y hY z hinj h_ball_bound height_product_bound_height_invariance_and_dependence => ?_⟩
  by_contra kernel_nonzero
  simp only [not_exists, not_lt] at kernel_nonzero
  have log_height_nonneg_2 : 0 ≤ Y := le_trans (by positivity) hY
  obtain ⟨s, h_sigma_over_sqrt_m⟩ : ∃ s : ℝ, s = Y ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := h_sigma_over_sqrt_m ▸ Real.rpow_nonneg log_height_nonneg_2 _
  have house_pow_le_pow_house : ∀ (n : ℕ) (x : ℝ), x = n / 12 → Y ^ x = s ^ n := by
    intro n x hx
    rw [h_sigma_over_sqrt_m, ← Real.rpow_natCast, ← Real.rpow_mul log_height_nonneg_2, hx]
    congr 1
    ring
  have y_eq_pow : Y = s ^ 12 := by rw [← house_pow_le_pow_house 12 1 (by norm_num), Real.rpow_one]
  have pow_k_eq_16 : Y ^ (1 / 6 : ℝ) = s ^ 2 := house_pow_le_pow_house 2 _ (by norm_num)
  have h32 : Y ^ (3 / 2 : ℝ) = s ^ 18 := house_pow_le_pow_house 18 _ (by norm_num)
  have pow_eq_x : Y ^ (9 / 4 : ℝ) = s ^ 27 := house_pow_le_pow_house 27 _ (by norm_num)
  have hs : s₀ ≤ s := by
    rw [y_eq_pow] at hY
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0 hY
  rw [pow_k_eq_16] at h_ball_bound
  rw [h32, y_eq_pow] at height_product_bound_height_invariance_and_dependence
  rw [pow_eq_x] at kernel_nonzero
  have valuation_bound_2 : ∀ i, sandwich_condition e s ((z i).1 : ℝ) ((z i).2 : ℝ) := height_product_bound_height_invariance_and_dependence
  have complex_sign_to_zmod2 : ∀ i, |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + coeff_matrix_from_poly g) ((z i).1 : ℝ) ((z i).2 : ℝ)| ≤ s ^ 27 := by
    intro i
    rw [← val_eq_2 hg]
    exact kernel_nonzero i
  have hne' : ∀ i j : Fin 3, i ≠ j → (z i).1 ≠ (z j).1 := fun i j hij h => hij (hinj h)
  have hw : ∀ i j, |((z i).1 : ℝ) - (z j).1| ≤ c * s ^ 2 := fun i j =>
    abs_sub_le_iff.mpr ⟨h_ball_bound i j, h_ball_bound j i⟩
  refine H s ((z 0).1) ((z 0).2) (((z 1).1 : ℝ) - (z 0).1) (((z 1).2 : ℝ) - (z 0).2)
    (((z 2).1 : ℝ) - (z 0).1) (((z 2).2 : ℝ) - (z 0).2) hs (valuation_bound_2 0) ?_ ?_ (complex_sign_to_zmod2 0) ?_ ?_
    (distinct_integers_separated (hne' 1 0 (by decide))) (distinct_integers_separated (hne' 2 0 (by decide)))
    ?_ (hw 1 0) (hw 2 0) ?_
  · convert valuation_bound_2 1 using 1 <;> ring
  · convert valuation_bound_2 2 using 1 <;> ring
  · convert complex_sign_to_zmod2 1 using 3 <;> ring
  · convert complex_sign_to_zmod2 2 using 3 <;> ring
  · convert distinct_integers_separated (hne' 1 2 (by decide)) using 2
    ring
  · intro h
    have := integer_determinant_zero ((z 1).1 - (z 0).1) ((z 1).2 - (z 0).2) ((z 2).1 - (z 0).1)
      ((z 2).2 - (z 0).2)
    push_cast at this
    exact this h

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
