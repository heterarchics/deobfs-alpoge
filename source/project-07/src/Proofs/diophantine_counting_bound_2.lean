module
public import Proofs.perturbed_approximation_bounds
public import Proofs.dyadic_partition_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace diophantine_approximation_bounds_5
open MvPolynomial

theorem diophantine_approx_bound_diophantine_approximation_bounds_4 (a : ℝ) (ha : Irrational a) (total_coeff_degree : (minpoly ℚ a).natDegree = 2)
    (approximation_bound_3 : irrational_theta_cardinality_bound) : ∃ extension_agrees_on_keys : ℝ, 0 ≤ extension_agrees_on_keys ∧ ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ extension_agrees_on_keys * (1 + l * (w + w)) := by
  obtain ⟨extension_agrees_on_keys, cone_element_from_finset⟩ := approximation_bound_3 a 1 ha (by rw [total_coeff_degree])
  have hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ extension_agrees_on_keys * (1 + l * (w + w)) := by
    intro s t w l T hw hl hT
    have h := cone_element_from_finset s t w l T hw hl hT
    simpa using h
  refine ⟨extension_agrees_on_keys, ?_, hR⟩
  have h := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
  simpa using h

theorem triangle_inequality_shift (a b κ B u v : ℝ) (boolean_component_weight : v ≤ 2 * B) (hκ : 0 ≤ κ) (hu : |u - a * v| ≤ κ * v) :
    |u - a * v - b| ≤ 2 * κ * B + |b| := by
  have h1 : |u - a * v - b| ≤ |u - a * v| + |b| := abs_sub _ _
  nlinarith

theorem fiber_card (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (a b a' b' κ algebraic_height_bounds_3 Γ : ℝ) (hk : 2 ≤ k)
    (ha : Irrational a) (total_coeff_degree : (minpoly ℚ a).natDegree = 2) (block_sign_matrix : a' ≠ a) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1 / 4) (h_kappa_eq_sum : κ ≤ |a' - a| / 4)
    (hsupp : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (htop : ∃ m ∈ F.support, m 0 = k ∧ m 1 = k) (height_product_bound_height_invariance_and_dependence : polynomial_coefficient_inequality_hilbert_irreducibility_main) (approximation_bound_3 : irrational_theta_cardinality_bound) :
    ∃ C : ℝ, ∀ (y B : ℝ) (T : Finset (ℤ × ℤ)), 1 ≤ y → 1 ≤ B →
      (∀ z ∈ T, B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B ∧ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧
        |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ algebraic_height_bounds_3 * y ^ 49 ∧
        |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
          Γ * B ^ (k - 2) * y ^ 49) →
      (T.card : ℝ) ≤ C * y ^ 42 := by
  obtain ⟨extension_agrees_on_keys, h_third_component, hR⟩ := diophantine_approx_bound_diophantine_approximation_bounds_4 a ha total_coeff_degree approximation_bound_3
  obtain ⟨K, B₀, integral_valuation_lift, hK, hcc⟩ :=
    multivariate_polynomial_cardinality_bound F k a b a' b' κ algebraic_height_bounds_3 Γ extension_agrees_on_keys hk block_sign_matrix hκ hκ₁ h_kappa_eq_sum hsupp htop height_product_bound_height_invariance_and_dependence hR
  obtain ⟨C₄, h_transfer_bound⟩ := polynomial_log_bound (algebraic_height_bounds_3 / K) 17
  have c_four_ge_one : 1 ≤ C₄ := by
    obtain ⟨J, -, left_kernel_of_one_minus_eps⟩ := h_transfer_bound 1 le_rfl
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    linarith
  set l₀ : ℝ := max 1 B₀ with hl₀
  set w₀ : ℝ := 2 * κ * l₀ + |b| with hw₀
  have l0_lower_bound : 1 ≤ l₀ := le_max_left _ _
  have w_nonneg_x : 0 ≤ w₀ := by positivity
  set A₁ : ℝ := extension_agrees_on_keys * (1 + l₀ * (w₀ + w₀))
  set A₂ : ℝ := extension_agrees_on_keys * (1 + 2 * K)
  set A₃ : ℝ := 2 * C₄ * max integral_valuation_lift 0
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have dense_in : 0 ≤ A₃ := by positivity
  refine ⟨A₁ + A₂ + A₃, fun y B T hy hB hT => ?_⟩
  have hy0 : 0 < y := by linarith
  have h_pow_bound_7 : 1 ≤ y ^ 42 := one_le_pow₀ hy
  have hB0 : 0 < B := by linarith
  by_cases hBs : B < B₀
  · have h1 : (T.card : ℝ) ≤ A₁ := by
      refine hR b (3 * B / 2) w₀ l₀ T w_nonneg_x l0_lower_bound fun z hz => ?_
      obtain ⟨h1, h2, h3, -⟩ := hT z hz
      have hs := triangle_inequality_shift a b κ B z.1 z.2 h2 hκ.le h3
      have h_degree_bound_9 : B ≤ l₀ := le_trans hBs.le (le_max_right _ _)
      refine ⟨by nlinarith, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  · push Not at hBs
    obtain ⟨J, hJ1, hJ2⟩ := h_transfer_bound y hy
    have h_cubic_bound : 0 < K * y ^ 32 := by positivity
    have h_convolution : 0 < K * y ^ 32 / B := by positivity
    have log_bound := dyadic_partition_cardinality_bound T (fun z => (z.1 : ℝ) - a * z.2 - b) (K * y ^ 32 / B)
      (extension_agrees_on_keys * (1 + 2 * K * y ^ 32)) (max integral_valuation_lift 0 * y ^ 41) J h_convolution ?_ ?_ ?_
    · have left_kernel_of_one_minus_eps : ((J : ℝ) + 1) ≤ C₄ * y := hJ2
      have pow_le_pow_y : y ^ 32 ≤ y ^ 42 := pow_le_pow_right₀ hy (by norm_num)
      have hQ : 0 ≤ max integral_valuation_lift 0 * y ^ 41 := by positivity
      have e1 : extension_agrees_on_keys * (1 + 2 * K * y ^ 32) ≤ A₂ * y ^ 42 := by
        have : 1 + 2 * K * y ^ 32 ≤ (1 + 2 * K) * y ^ 42 := by nlinarith
        calc extension_agrees_on_keys * (1 + 2 * K * y ^ 32) ≤ extension_agrees_on_keys * ((1 + 2 * K) * y ^ 42) :=
              mul_le_mul_of_nonneg_left this h_third_component
          _ = A₂ * y ^ 42 := by ring
      have e2 : 2 * ((J : ℝ) + 1) * (max integral_valuation_lift 0 * y ^ 41) ≤ A₃ * y ^ 42 := by
        calc 2 * ((J : ℝ) + 1) * (max integral_valuation_lift 0 * y ^ 41) ≤ 2 * (C₄ * y) * (max integral_valuation_lift 0 * y ^ 41) := by
              gcongr
          _ = A₃ * y ^ 42 := by ring
      have eval_rename_sum_inr_eq_aeval_map : 0 ≤ A₁ * y ^ 42 := by positivity
      calc (T.card : ℝ) ≤ extension_agrees_on_keys * (1 + 2 * K * y ^ 32) + 2 * ((J : ℝ) + 1) * (max integral_valuation_lift 0 * y ^ 41) := by
            exact_mod_cast log_bound
        _ ≤ (A₁ + A₂ + A₃) * y ^ 42 := by nlinarith
    · intro z hz
      obtain ⟨h1, -, -, h4, -⟩ := hT z hz
      have boolean_component_weight : (0 : ℝ) < z.2 := by linarith
      have hCs : 0 ≤ algebraic_height_bounds_3 * y ^ 49 := le_trans (by positivity) h4
      rw [show K * y ^ 32 / B * 2 ^ (J + 1) = K * y ^ 32 * 2 ^ (J + 1) / B by ring, lt_div_iff₀ hB0]
      have e1 : |(z.1 : ℝ) - a * z.2 - b| * B ≤ algebraic_height_bounds_3 * y ^ 49 :=
        le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h4
      have e2 : algebraic_height_bounds_3 * y ^ 49 = algebraic_height_bounds_3 / K * y ^ 17 * (K * y ^ 32) := by
        field_simp
      have eval_rename_sum_inr_eq_aeval_map : algebraic_height_bounds_3 / K * y ^ 17 * (K * y ^ 32) < 2 ^ (J + 1) * (K * y ^ 32) :=
        mul_lt_mul_of_pos_right hJ1 h_cubic_bound
      linarith
    · refine le_trans (hR b (3 * B / 2) (K * y ^ 32 / B) B _ h_convolution.le hB fun z hz => ?_) (le_of_eq ?_)
      · rw [Finset.mem_filter] at hz
        obtain ⟨h1, h2, -⟩ := hT z hz.1
        refine ⟨hz.2.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith
      · congr 1
        field_simp
        ring
    · intro σ hσ
      constructor
      · refine le_trans (hcc y B σ 1 _ hy hBs hB hσ (Or.inl rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _
      · refine le_trans (hcc y B σ (-1) _ hy hBs hB hσ (Or.inr rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _

end diophantine_approximation_bounds_5
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
