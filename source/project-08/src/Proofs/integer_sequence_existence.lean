module
public import Proofs.bounded_coefficient_polynomial
public import Proofs.power_series_coeff_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real PowerSeries Matrix power_series_coeff_bounds

private theorem linear_independence_of_algebraic_element {K : Type} [Field K] [CharZero K] (mp : Polynomial ℤ)
    (log_height_rational_bound : ∀ r : ℚ, Polynomial.aeval r mp ≠ 0) (θ : K) (hθ : Polynomial.aeval θ mp = 0)
    (x y : ℚ) (h : (x : K) + y * θ = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have h_theta_eq : θ = algebraMap ℚ K (-x / y) := by
      have hy' : (y : K) ≠ 0 := Rat.cast_ne_zero.mpr hy
      rw [eq_ratCast]
      push_cast
      field_simp
      linear_combination h
    rw [h_theta_eq, Polynomial.aeval_algebraMap_apply] at hθ
    exact log_height_rational_bound _ ((FaithfulSMul.algebraMap_eq_zero_iff ℚ K).mp hθ)

private theorem arithmetic_bound_hm (h m M : ℕ) (hh : h ≤ 3) (hm : m < M) : h * m + 1 ≤ 10 * M := by
  have : h * m ≤ 3 * m := Nat.mul_le_mul_right m hh
  omega

private noncomputable def remainder_coefficient (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (p h : ℕ) (a b : ℤ)
    (mp : Polynomial ℤ) (D i m : ℕ) (k : Fin (D + 1) × Fin (D + 1)) : ℤ :=
  (weighted_polynomial_transform p h a b (coeff_composite_power_series P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m %ₘ mp).coeff i

private theorem decomposition_into_rational_and_theta (P : ℕ → Polynomial ℤ) (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (j₀ : ℤ) (mp : Polynomial ℤ) (hmp : mp.Monic) (h_deg_eq_two : mp.natDegree = 2)
    (h p : ℕ) (a b : ℤ) (D M m : ℕ) (c : Fin (D + 1) × Fin (D + 1) → ℚ)
    {K : Type} [Field K] [CharZero K] (θ : K) (hθ : Polynomial.aeval θ mp = 0)
    (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * ∑ k, (c k : K) *
        Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h)
          (coeff_composite_power_series P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) =
      ((∑ k, (remainder_coefficient P M j₀ p h a b mp D 0 m k : ℚ) * c k : ℚ) : K) +
        ((∑ k, (remainder_coefficient P M j₀ p h a b mp D 1 m k : ℚ) * c k : ℚ) : K) * θ := by
  rw [Finset.mul_sum]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, aeval_substitution_identity_power_series_coeff_bounds p h a b _ m (coeff_natDegree_le_auxiliary P hPdeg M j₀ _ m) θ hp,
    aeval_quadratic_mod_reduction mp _ hmp h_deg_eq_two θ hθ, remainder_coefficient, remainder_coefficient]
  ring

private theorem main_existence_of_integer_sequences (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (h_coeff_nat_abs_bound : ∀ n i, ((P n).coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n))
    (j₀ : ℤ) (sieve_bound : |j₀| ≤ 1728)
    (hP : ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 →
      (modular_equation_condition (j₀ : K) u φ ↔ ∀ n, ((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n) * coeff n φ =
        Polynomial.aeval u (P n)))
    (mp : Polynomial ℤ) (hmp : mp.Monic) (h_deg_eq_two : mp.natDegree = 2)
    (log_height_rational_bound : ∀ r : ℚ, Polynomial.aeval r mp ≠ 0)
    (n_dim : ℂ) (h_continuous_theta : Polynomial.aeval n_dim mp = 0) (h_im_lower_bound : 1 / 2 ≤ |n_dim.im|) (h_bounded_dependence_8 : ‖n_dim‖ = 1)
    (h : ℕ) (hh : h ≤ 3) (p : ℕ) (hp : 2 ^ 2 ^ 160 ≤ p) (a b : ℤ)
    (hab : ‖(a : ℂ) + b * n_dim‖ ^ 2 = p) (D M : ℕ) (hD : D ≤ 10 ^ 9) (hM : M ≤ 10 ^ 16) :
    ∃ α β : ℕ → Fin (D + 1) × Fin (D + 1) → ℤ,
      (∀ m < M, ∀ k, |(α m k : ℝ)| ≤ (p : ℝ) ^ (10 * M) ∧ |(β m k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧
      ∀ c : Fin (D + 1) × Fin (D + 1) → ℚ,
        ((∀ m < M, ∑ k, (α m k : ℚ) * c k = 0 ∧ ∑ k, (β m k : ℚ) * c k = 0) ↔
          ∀ (K : Type) [Field K] [CharZero K] (θ : K) (φ : K⟦X⟧), Polynomial.aeval θ mp = 0 →
            modular_equation_condition (j₀ : K) (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) φ →
              (X : K⟦X⟧) ^ M ∣
                MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c)) := by
  classical
  have h_arith_eq : 3 * threshold_bound_power_series_coeff_bounds M ^ (2 * D) ≤ p := le_trans (exponential_bound_2_pow_160 M D hM hD) hp
  have h_one_le_p : 1 ≤ p := le_trans (Nat.succ_le_of_lt (by unfold threshold_bound_power_series_coeff_bounds; positivity)) h_arith_eq
  have hpn : p ≠ 0 := Nat.pos_iff_ne_zero.mp h_one_le_p
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h_one_le_p
  have h_map_algebra : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpn
  have norm_eq_one_x : ‖((a : ℂ) + b * n_dim) ^ (2 * h) / (p : ℂ) ^ h‖ = 1 := by
    rw [norm_div, norm_pow, norm_pow, pow_mul, hab, Complex.norm_natCast]
    exact div_self (pow_ne_zero _ (by exact_mod_cast hpn))
  refine ⟨remainder_coefficient P M j₀ p h a b mp D 0, remainder_coefficient P M j₀ p h a b mp D 1, ?_, ?_⟩
  · intro m hm k
    have hW := aeval_polynomial_combination_bound P hPdeg h_coeff_nat_abs_bound M j₀ sieve_bound D ((k.1 : ℕ), (k.2 : ℕ))
      (Nat.lt_succ_iff.mp k.1.isLt) (Nat.lt_succ_iff.mp k.2.isLt) m hm _ norm_eq_one_x
    have hR := aeval_substitution_identity_power_series_coeff_bounds p h a b (coeff_composite_power_series P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m
      (coeff_natDegree_le_auxiliary P hPdeg M j₀ _ m) n_dim h_map_algebra
    obtain ⟨h0, h1⟩ := coeff_bound_on_unit_circle_power_series_coeff_bounds mp
      (weighted_polynomial_transform p h a b (coeff_composite_power_series P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m) hmp h_deg_eq_two n_dim h_continuous_theta
      h_im_lower_bound h_bounded_dependence_8
    have h3 : (3 : ℝ) * (threshold_bound_power_series_coeff_bounds M : ℝ) ^ (2 * D) ≤ p := by
      exact_mod_cast h_arith_eq
    have exp_nilpotent_intertiner : h * m + 1 ≤ 10 * M := arithmetic_bound_hm h m M hh hm
    have hnorm : 3 * ‖Polynomial.aeval n_dim
        (weighted_polynomial_transform p h a b (coeff_composite_power_series P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m)‖ ≤
        (p : ℝ) ^ (10 * M) := by
      rw [← hR, norm_mul, norm_pow, Complex.norm_natCast]
      calc 3 * ((p : ℝ) ^ (h * m) * ‖Polynomial.aeval (((a : ℂ) + b * n_dim) ^ (2 * h) / (p : ℂ) ^ h)
              (coeff_composite_power_series P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m)‖)
            ≤ (p : ℝ) ^ (h * m) * (3 * (threshold_bound_power_series_coeff_bounds M : ℝ) ^ (2 * D)) := by
              rw [mul_left_comm]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (p : ℝ) ^ (h * m) * p := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (p : ℝ) ^ (h * m + 1) := by ring
        _ ≤ (p : ℝ) ^ (10 * M) := pow_le_pow_right₀ hp1 exp_nilpotent_intertiner
    exact ⟨h0.trans hnorm, h1.trans hnorm⟩
  · intro c
    constructor
    · intro hrows K _ _ θ φ hθ h_intro_b
      have hp_w : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hpn
      have h_mul_eq_one_2 : (a : K) + b * θ ≠ 0 := by
        intro h0
        obtain ⟨ha, hb⟩ := linear_independence_of_algebraic_element mp log_height_rational_bound θ hθ (a : ℚ) (b : ℚ) (by simpa using h0)
        have ha' : a = 0 := by exact_mod_cast ha
        have hb' : b = 0 := by exact_mod_cast hb
        have hp0 : ((p : ℕ) : ℝ) = 0 := by rw [← hab, ha', hb']; simp
        exact hpn (by exact_mod_cast hp0)
      have hu : ((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h ≠ 0 :=
        div_ne_zero (pow_ne_zero _ h_mul_eq_one_2) (pow_ne_zero _ hp_w)
      have group_convolution_form := (hP K _ φ hu).mp h_intro_b
      rw [divisibility_iff_coefficient_vanishing P M D j₀ _ φ (fun n _ => group_convolution_form n) c]
      intro m hm
      have v_le_bound_expr := decomposition_into_rational_and_theta P hPdeg j₀ mp hmp h_deg_eq_two h p a b D M m c θ hθ hp_w
      rw [(hrows m hm).1, (hrows m hm).2, Rat.cast_zero, zero_mul, add_zero] at v_le_bound_expr
      exact (mul_eq_zero.mp v_le_bound_expr).resolve_left (pow_ne_zero _ hp_w)
    · intro cubic_diophantine_bound_for_helper_fn m hm
      have huc : ((a : ℂ) + b * n_dim) ^ (2 * h) / (p : ℂ) ^ h ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at norm_eq_one_x
        exact zero_ne_one norm_eq_one_x
      have h_intro_b : modular_equation_condition (j₀ : ℂ) (((a : ℂ) + b * n_dim) ^ (2 * h) / (p : ℂ) ^ h)
          (PowerSeries.mk fun n => Polynomial.aeval (((a : ℂ) + b * n_dim) ^ (2 * h) / (p : ℂ) ^ h)
            (P n) / ((6 * (3 * n + 1).factorial : ℕ) : ℂ) ^ (100 * n)) := by
        rw [hP ℂ _ _ huc]
        intro n
        rw [PowerSeries.coeff_mk, mul_div_cancel₀]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))
      have group_convolution_form := (hP ℂ _ _ huc).mp h_intro_b
      have hdvd := cubic_diophantine_bound_for_helper_fn ℂ n_dim _ h_continuous_theta h_intro_b
      rw [divisibility_iff_coefficient_vanishing P M D j₀ _ _ (fun n _ => group_convolution_form n) c] at hdvd
      have v_le_bound_expr := decomposition_into_rational_and_theta P hPdeg j₀ mp hmp h_deg_eq_two h p a b D M m c n_dim h_continuous_theta h_map_algebra
      rw [hdvd m hm, mul_zero] at v_le_bound_expr
      exact linear_independence_of_algebraic_element mp log_height_rational_bound n_dim h_continuous_theta _ _ v_le_bound_expr.symm

private theorem reduction_2 (hm_applied : uniqueness_mod_p_valuation_height_bounds_5) (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hab : a ^ 2 + b ^ 2 = p) (Φ : ∀ (K : Type) [Field K] [CharZero K], K → K⟦X⟧ → Prop) :
    (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), cm_point_condition p 1728 u →
        modular_equation_condition ((1728 : ℤ) : K) u φ → Φ K u φ) ↔
      ∀ (K : Type) [Field K] [CharZero K] (θ : K) (φ : K⟦X⟧),
        Polynomial.aeval θ (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 0 →
        modular_equation_condition ((1728 : ℤ) : K) (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) φ →
          Φ K (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) φ := by
  have hp_w : ∀ (K : Type) [Field K] [CharZero K], (p : K) ≠ 0 := fun K _ _ => by
    exact_mod_cast hp.ne_zero
  constructor
  · intro H K _ _ θ φ hθ hφ
    refine H K _ φ ⟨a, b, θ, Or.inl ⟨rfl, by simpa using hθ, hab, ?_⟩⟩ hφ
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (hp_w K))]
  · intro H K _ _ u φ hu hφ
    obtain ⟨a', b', θ, hc⟩ := hu
    rcases hc with ⟨-, hθ, hab', hu⟩ | ⟨h0, -⟩
    swap
    · norm_num at h0
    have h_sum_squares_eq_p_2 : (a : K) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
    have witt_vector_additive : cm_point_condition p 1728 (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) :=
      ⟨a, b, θ, Or.inl ⟨rfl, hθ, hab, by rw [div_mul_cancel₀ _ (pow_ne_zero _ (hp_w K))]⟩⟩
    have cm_point_condition_2 : cm_point_condition p 1728 u := ⟨a', b', θ, Or.inl ⟨rfl, hθ, hab', hu⟩⟩
    rcases hm_applied K p 1728 _ u hp witt_vector_additive cm_point_condition_2 with h | h
    · subst h
      exact H K θ φ (by simpa using hθ) hφ
    · have H_product_rule : ((a : K) + b * θ) * ((a : K) + b * (-θ)) = p := by
        linear_combination (-(b : K) ^ 2) * hθ + h_sum_squares_eq_p_2
      have u_zero_one_zero : ((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2 *
          (((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2) = 1 := by
        rw [div_mul_div_comm, ← mul_pow, H_product_rule, ← pow_add]
        exact div_self (pow_ne_zero _ (hp_w K))
      have key : u = ((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2 := by
        calc u = u * (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2 *
              (((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2)) := by rw [u_zero_one_zero, mul_one]
          _ = u * (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) *
              (((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2) := by ring
          _ = _ := by rw [h, one_mul]
      subst key
      exact H K (-θ) φ (by simp; linear_combination hθ) hφ

private theorem reduction_j0 (hm_applied : uniqueness_mod_p_valuation_height_bounds_5) (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hab : a ^ 2 - a * b + b ^ 2 = p) (Φ : ∀ (K : Type) [Field K] [CharZero K], K → K⟦X⟧ → Prop) :
    (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), cm_point_condition p 0 u →
        modular_equation_condition ((0 : ℤ) : K) u φ → Φ K u φ) ↔
      ∀ (K : Type) [Field K] [CharZero K] (θ : K) (φ : K⟦X⟧),
        Polynomial.aeval θ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) = 0 →
        modular_equation_condition ((0 : ℤ) : K) (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) φ →
          Φ K (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) φ := by
  have hp_w : ∀ (K : Type) [Field K] [CharZero K], (p : K) ≠ 0 := fun K _ _ => by
    exact_mod_cast hp.ne_zero
  constructor
  · intro H K _ _ θ φ hθ hφ
    refine H K _ φ ⟨a, b, θ, Or.inr ⟨rfl, by simpa using hθ, hab, ?_⟩⟩ hφ
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (hp_w K))]
  · intro H K _ _ u φ hu hφ
    obtain ⟨a', b', θ, hc⟩ := hu
    rcases hc with ⟨h0, -⟩ | ⟨-, hθ, hab', hu⟩
    · norm_num at h0
    have h_sum_squares_eq_p_2 : (a : K) ^ 2 - (a : K) * b + (b : K) ^ 2 = p := by exact_mod_cast hab
    have witt_vector_additive : cm_point_condition p 0 (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) :=
      ⟨a, b, θ, Or.inr ⟨rfl, hθ, hab, by rw [div_mul_cancel₀ _ (pow_ne_zero _ (hp_w K))]⟩⟩
    have cm_point_condition_2 : cm_point_condition p 0 u := ⟨a', b', θ, Or.inr ⟨rfl, hθ, hab', hu⟩⟩
    rcases hm_applied K p 0 _ u hp witt_vector_additive cm_point_condition_2 with h | h
    · subst h
      exact H K θ φ (by simpa using hθ) hφ
    · have H_product_rule : ((a : K) + b * θ) * ((a : K) + b * (-1 - θ)) = p := by
        linear_combination (-(b : K) ^ 2) * hθ + h_sum_squares_eq_p_2
      have u_zero_one_zero : ((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3 *
          (((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3) = 1 := by
        rw [div_mul_div_comm, ← mul_pow, H_product_rule, ← pow_add]
        exact div_self (pow_ne_zero _ (hp_w K))
      have key : u = ((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3 := by
        calc u = u * (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3 *
              (((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3)) := by rw [u_zero_one_zero, mul_one]
          _ = u * (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) *
              (((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3) := by ring
          _ = _ := by rw [h, one_mul]
      subst key
      exact H K (-1 - θ) φ (by simp; linear_combination hθ) hφ

private def tower_two_pow (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem security_parameter_equals_tower_two_pow_160_galois_torsion_height : security_parameter_bound = tower_two_pow 160 := rfl

private theorem tower_double_exponential_unfold (k : ℕ) : tower_two_pow k = 2 ^ 2 ^ k := rfl

private theorem x2_plus_1_properties (a b : ℤ) :
    (Polynomial.X ^ 2 + 1 : Polynomial ℤ).Monic ∧
      (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 ∧
      (∀ r : ℚ, Polynomial.aeval r (Polynomial.X ^ 2 + 1 : Polynomial ℤ) ≠ 0) ∧
      Polynomial.aeval Complex.I (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 0 ∧
      1 / 2 ≤ |Complex.I.im| ∧ ‖Complex.I‖ = 1 ∧
      ‖(a : ℂ) + b * Complex.I‖ ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  refine ⟨by monicity!, by compute_degree!, fun r => ?_, by simp, by simp; norm_num, by simp, ?_⟩
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    positivity
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring

private theorem x2_plus_x_plus_1_properties (a b : ℤ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).Monic ∧
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).natDegree = 2 ∧
      (∀ r : ℚ, Polynomial.aeval r (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ≠ 0) ∧
      Polynomial.aeval (⟨-1 / 2, √3 / 2⟩ : ℂ)
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) = 0 ∧
      1 / 2 ≤ |(⟨-1 / 2, √3 / 2⟩ : ℂ).im| ∧ ‖(⟨-1 / 2, √3 / 2⟩ : ℂ)‖ = 1 ∧
      ‖(a : ℂ) + b * (⟨-1 / 2, √3 / 2⟩ : ℂ)‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  have h_inter_prop : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  refine ⟨by monicity!, by compute_degree!, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    intro h
    nlinarith [sq_nonneg (2 * r + 1)]
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    refine Complex.ext ?_ ?_
    · simp [pow_two]
      linear_combination (-1 / 4 : ℝ) * h_inter_prop
    · simp [pow_two]
      ring
  · show 1 / 2 ≤ |√3 / 2|
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linear_combination (1 / 4 : ℝ) * h_inter_prop
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    linear_combination ((b : ℝ) ^ 2 / 4) * h_inter_prop

theorem matrix_kernel_equivalence_valuation_height_bounds_5_2 : matrix_kernel_equivalence_valuation_height_bounds_5_3 := by
  intro hAC hm_applied p D M hp h_log_height_bound_2 hD hM
  have hp2 : 2 ^ 2 ^ 160 ≤ p := by
    rw [security_parameter_equals_tower_two_pow_160_galois_torsion_height, tower_double_exponential_unfold] at h_log_height_bound_2
    exact h_log_height_bound_2
  obtain ⟨P₁, hP₁, algebraic_closure_1728⟩ := hAC 1728 (Or.inr rfl)
  obtain ⟨P₀, hP₀, h_ac_result⟩ := hAC 0 (Or.inl rfl)
  obtain ⟨α₁, β₁, hb₁, hi₁⟩ : ∃ α β : ℕ → Fin (D + 1) × Fin (D + 1) → ℤ,
      (∀ m < M, ∀ k, |(α m k : ℝ)| ≤ (p : ℝ) ^ (10 * M) ∧ |(β m k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧
      ∀ c : Fin (D + 1) × Fin (D + 1) → ℚ,
        ((∀ m < M, ∑ k, (α m k : ℚ) * c k = 0 ∧ ∑ k, (β m k : ℚ) * c k = 0) ↔
          ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), cm_point_condition p 1728 u →
            modular_equation_condition ((1728 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((1728 : ℤ) : K) + X, C ((1728 : ℤ) : K) + φ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c)) := by
    by_cases hrep : ∃ a b : ℤ, a ^ 2 + b ^ 2 = p
    · obtain ⟨a, b, hab⟩ := hrep
      obtain ⟨hm1, exponential_inverse_for_level_two, m_ge_three, exp_inv_level_two, h_max_lt_chain, h_one_le_pow_7, h_iterate_bound_5⟩ := x2_plus_1_properties a b
      obtain ⟨α, β, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hiff⟩ := main_existence_of_integer_sequences P₁ (fun n => ((hP₁ n).1)) (fun n i => (hP₁ n).2 i)
        1728 (by norm_num) algebraic_closure_1728 _ hm1 exponential_inverse_for_level_two m_ge_three _ exp_inv_level_two h_max_lt_chain h_one_le_pow_7 2 (by norm_num) p hp2 a b
        (h_iterate_bound_5.trans (by exact_mod_cast hab)) D M hD hM
      refine ⟨α, β, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, fun c => (hiff c).trans ?_⟩
      exact (reduction_2 hm_applied p hp a b hab (fun K _ _ _ φ => (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C ((1728 : ℤ) : K) + X, C ((1728 : ℤ) : K) + φ]
          (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c))).symm
    · refine ⟨0, 0, fun m _ k => by simp, fun c => ?_⟩
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, and_self,
        implies_true, true_iff]
      intro K _ _ u φ hu
      exfalso
      obtain ⟨a, b, θ, h | h⟩ := hu
      · exact hrep ⟨a, b, h.2.2.1⟩
      · exact absurd h.1 (by norm_num)
  obtain ⟨α₀, β₀, hb₀, hi₀⟩ : ∃ α β : ℕ → Fin (D + 1) × Fin (D + 1) → ℤ,
      (∀ m < M, ∀ k, |(α m k : ℝ)| ≤ (p : ℝ) ^ (10 * M) ∧ |(β m k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧
      ∀ c : Fin (D + 1) × Fin (D + 1) → ℚ,
        ((∀ m < M, ∑ k, (α m k : ℚ) * c k = 0 ∧ ∑ k, (β m k : ℚ) * c k = 0) ↔
          ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), cm_point_condition p 0 u →
            modular_equation_condition ((0 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((0 : ℤ) : K) + X, C ((0 : ℤ) : K) + φ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c)) := by
    by_cases hrep : ∃ a b : ℤ, a ^ 2 - a * b + b ^ 2 = p
    · obtain ⟨a, b, hab⟩ := hrep
      obtain ⟨hm1, exponential_inverse_for_level_two, m_ge_three, exp_inv_level_two, h_max_lt_chain, h_one_le_pow_7, h_iterate_bound_5⟩ := x2_plus_x_plus_1_properties a b
      obtain ⟨α, β, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hiff⟩ := main_existence_of_integer_sequences P₀ (fun n => ((hP₀ n).1)) (fun n i => (hP₀ n).2 i)
        0 (by norm_num) h_ac_result _ hm1 exponential_inverse_for_level_two m_ge_three _ exp_inv_level_two h_max_lt_chain h_one_le_pow_7 3 (by norm_num) p hp2 a b
        (h_iterate_bound_5.trans (by exact_mod_cast hab)) D M hD hM
      refine ⟨α, β, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, fun c => (hiff c).trans ?_⟩
      exact (reduction_j0 hm_applied p hp a b hab (fun K _ _ _ φ => (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C ((0 : ℤ) : K) + X, C ((0 : ℤ) : K) + φ]
          (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c))).symm
    · refine ⟨0, 0, fun m _ k => by simp, fun c => ?_⟩
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, and_self,
        implies_true, true_iff]
      intro K _ _ u φ hu
      exfalso
      obtain ⟨a, b, θ, h | h⟩ := hu
      · exact absurd h.1 (by norm_num)
      · exact hrep ⟨a, b, h.2.2.1⟩
  let e : (Fin 2 × Fin M) × Fin 2 ≃ Fin (4 * M) :=
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv).trans
      (finCongr (by ring))
  let row : (Fin 2 × Fin M) × Fin 2 → Fin (D + 1) × Fin (D + 1) → ℤ := fun x =>
    if x.1.1 = 0 then (if x.2 = 0 then α₁ x.1.2 else β₁ x.1.2)
    else (if x.2 = 0 then α₀ x.1.2 else β₀ x.1.2)
  refine ⟨Matrix.of fun i k => row (e.symm i) k, ?_, fun c => ?_⟩
  · intro i k
    have h1 := hb₁ _ (e.symm i).1.2.isLt k
    have h0 := hb₀ _ (e.symm i).1.2.isLt k
    simp only [Matrix.of_apply, row]
    split_ifs
    · exact h1.1
    · exact h1.2
    · exact h0.1
    · exact h0.2
  · have hrows : (Matrix.of fun i k => row (e.symm i) k).map (Int.cast : ℤ → ℚ) *ᵥ c = 0 ↔
        ∀ x, ∑ k, (row x k : ℚ) * c k = 0 := by
      rw [funext_iff, ← e.forall_congr_right]
      simp [Matrix.mulVec, dotProduct]
    rw [hrows]
    simp only [Prod.forall, Fin.forall_fin_two, row]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    have hsplit : divisibility_condition_valuation_height_bounds_5 p M (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c) ↔
        (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), cm_point_condition p 1728 u →
            modular_equation_condition ((1728 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((1728 : ℤ) : K) + X, C ((1728 : ℤ) : K) + φ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c)) ∧
        (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), cm_point_condition p 0 u →
            modular_equation_condition ((0 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((0 : ℤ) : K) + X, C ((0 : ℤ) : K) + φ] (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D c)) := by
      constructor
      · intro hV
        exact ⟨fun K _ _ u φ => hV K 1728 u φ, fun K _ _ u φ => hV K 0 u φ⟩
      · rintro ⟨h1, h0⟩ K _ _ j₀ u φ hu
        have hj : j₀ = 1728 ∨ j₀ = 0 := by
          obtain ⟨a, b, θ, h | h⟩ := hu
          · exact Or.inl h.1
          · exact Or.inr h.1
        rcases hj with rfl | rfl
        · exact h1 K u φ hu
        · exact h0 K u φ hu
    rw [hsplit, ← hi₁ c, ← hi₀ c]
    constructor
    · rintro ⟨h1, h0⟩
      exact ⟨fun m hm => ⟨(h1 ⟨m, hm⟩).1, (h1 ⟨m, hm⟩).2⟩,
        fun m hm => ⟨(h0 ⟨m, hm⟩).1, (h0 ⟨m, hm⟩).2⟩⟩
    · rintro ⟨h1, h0⟩
      exact ⟨fun m => h1 m m.isLt, fun m => h0 m m.isLt⟩

end valuation_height_bounds_4
