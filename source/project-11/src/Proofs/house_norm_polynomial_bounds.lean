import Proofs.house_height_properties
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework MvPolynomial polynomial_norm_bounds

section Field
variable {F : Type} [Field F] [NumberField F]

namespace polynomial_norm_bounds
variable {σ : Type}

theorem norm_mul_le_mul_polynomial_norm_bounds {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : poly_house_sum_house_and_log_height_properties p ≤ a)
    (hq : poly_house_sum_house_and_log_height_properties q ≤ b) : poly_house_sum_house_and_log_height_properties (p * q) ≤ a * b :=
  (house_poly_mul_le_house_height_properties p q).trans (mul_le_mul hp hq (poly_house_sum_nonneg_house_and_log_height_properties q) ((poly_house_sum_nonneg_house_and_log_height_properties p).trans
      hp))

theorem norm_add_le_add_house_and_log_height_properties {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : poly_house_sum_house_and_log_height_properties p ≤ a)
    (hq : poly_house_sum_house_and_log_height_properties q ≤ b) : poly_house_sum_house_and_log_height_properties (p + q) ≤ a + b :=
  (house_poly_add_le_house_height_properties p q).trans (add_le_add hp hq)

theorem norm_sub_le_add_house_and_log_height_properties {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : poly_house_sum_house_and_log_height_properties p ≤ a)
    (hq : poly_house_sum_house_and_log_height_properties q ≤ b) : poly_house_sum_house_and_log_height_properties (p - q) ≤ a + b :=
  (house_poly_sub_le p q).trans (add_le_add hp hq)

theorem norm_pow_le_pow_house_and_log_height_properties {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : poly_house_sum_house_and_log_height_properties p ≤ a) (n : ℕ) :
    poly_house_sum_house_and_log_height_properties (p ^ n) ≤ a ^ n :=
  (house_poly_pow_le p n).trans (pow_le_pow_left₀ (poly_house_sum_nonneg_house_and_log_height_properties p) hp n)

theorem norm_X_pow_le_one_house_and_log_height_properties (v : σ) (n : ℕ) : poly_house_sum_house_and_log_height_properties ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (norm_pow_le_pow_house_and_log_height_properties (poly_house_sum_X_le v) n).trans (by rw [one_pow])

theorem norm_const_le_exp (M : ℤ) : poly_house_sum_house_and_log_height_properties (C (M : 𝓞 F) : MvPolynomial σ (𝓞
    F)) ≤ Real.exp (bounded_height_framework.negation_vector M) := by
  rw [poly_house_sum_C]
  exact house_le_exp_height_house_height_properties M

end polynomial_norm_bounds

theorem house_le_matrix_norm {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ max_house_of_matrix_entries B := by
  unfold max_house_of_matrix_entries
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem max_norm_ge_one {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ max_house_of_matrix_entries B :=
  le_max_left _ _

variable {N q d r₁ : ℕ}

private theorem norm_of_polynomial_entry_bound (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i :
    Fin N) (b : Fin (N - 1)) :
    poly_house_sum_house_and_log_height_properties (matrix_row_poly (𝓞 F) B f i b : MvPolynomial (case_sum_type N q d r₁) (𝓞 F)) ≤ N * max_house_of_matrix_entries B := by
  unfold matrix_row_poly
  refine (poly_house_sum_finset_sum_le_house_and_log_height_properties _ _).trans ?_
  calc ∑ j : Fin N, poly_house_sum_house_and_log_height_properties (C (B f i j) * X (case_sum_type.y b j) : MvPolynomial (case_sum_type N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, max_house_of_matrix_entries B * 1 := Finset.sum_le_sum fun j _ =>
        polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (by
            rw [poly_house_sum_C]; exact house_le_matrix_norm B f i j)
          (poly_house_sum_X_le _)
    _ = N * max_house_of_matrix_entries B := by simp

private theorem norm_of_special_poly_bound (j : Fin N) :
    poly_house_sum_house_and_log_height_properties (minor_det_poly (𝓞 F) j : MvPolynomial (case_sum_type N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold minor_det_poly
  have h1 : poly_house_sum_house_and_log_height_properties ((-1 : MvPolynomial (case_sum_type N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (polynomial_norm_bounds.norm_pow_le_pow_house_and_log_height_properties (a := 1) (by
        rw [poly_house_sum_neg]; exact poly_house_sum_one_le) _).trans
      (by rw [one_pow])
  have h2 := gauss_norm_det_bound (Matrix.of fun b i : Fin (N - 1) =>
    (X (case_sum_type.y b (skip_index_height_and_lattice_definitions j i)) : MvPolynomial (case_sum_type N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact poly_house_sum_X_le _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds h1 h2
    _ = _ := one_mul _

private theorem variable_times_coeff_norm_le_one (G : index_type_q_r N q r₁ → ℕ) (g : index_type_q_r N q r₁) :
    poly_house_sum_house_and_log_height_properties (X (case_sum_type.A g) * group_product_poly (𝓞 F) G g : MvPolynomial (case_sum_type N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold group_product_poly
  calc _ ≤ 1 * 1 := polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le _)
        ((poly_house_sum_finset_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => poly_house_sum_nonneg_house_and_log_height_properties _)
          (fun g' _ => polynomial_norm_bounds.norm_X_pow_le_one_house_and_log_height_properties _ _)))
    _ = 1 := one_mul 1

def complexity_bound_expression_polynomial_system_degree_bounds (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (linear_in_d_bound N q d t + 1) * ((scaled_power_bound_height_and_lattice_definitions N q t : ℝ) + 1) * max_house_of_matrix_entries B *
    Real.exp (bounded_height_framework.negation_vector M) ^ (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t) * Real.exp (bounded_height_framework.negation_vector M₀)

theorem norm_of_main_poly_bound {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_lift_growth_bound :
    Fin d → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j_eq_j_prime : pair_element ≤ d) (j₁ j₂ : Fin N) (x : variable_sum_type N q d (squared_growth_rate_bound N t)) :
    poly_house_sum_house_and_log_height_properties (multivariable_poly_construction N q d t (𝓞 F) B h_lift_growth_bound M M₀ pair_element j₁ j₂ x) ≤ 2 * complexity_bound_expression_polynomial_system_degree_bounds N q d t B M M₀ := by
  have hH : 1 ≤ max_house_of_matrix_entries B := max_norm_ge_one B
  have h_eval_eq_zero : 1 ≤ Real.exp (bounded_height_framework.negation_vector M) := Real.one_le_exp (polynomial_norm_bounds.floor_nonneg_2 M)
  have h_one_le_exp : 1 ≤ Real.exp (bounded_height_framework.negation_vector M₀) := Real.one_le_exp (polynomial_norm_bounds.floor_nonneg_2 M₀)
  have spectrum_map_composition_2 : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_rank_function : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have zmod_two_2 : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) h_rank_function
  have h_factorial_le : ((N - 1).factorial : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (linear_in_d_bound N q d t + 1) := one_le_pow₀ (by linarith)
  have h_sigma_eval_sub : (d : ℝ) ^ (linear_in_d_bound N q d t) ≤ ((d : ℝ) + 1) ^ (linear_in_d_bound N q d t + 1) :=
    (pow_le_pow_left₀ moller_character_formula (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have h_deriv_bound_2 : (pair_element : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (linear_in_d_bound N q d t + 1) :=
    (by have : (pair_element : ℝ) ≤ d := by exact_mod_cast j_eq_j_prime
        linarith : (pair_element : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have valuation_subring_integral_2 : (0 : ℝ) ≤ scaled_power_bound_height_and_lattice_definitions N q t := Nat.cast_nonneg _
  have analytic_approx : (1 : ℝ) ≤ (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (bounded_height_framework.negation_vector M) ^ (squared_growth_rate_bound N t) ≤ Real.exp (bounded_height_framework.negation_vector M) ^ (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t) :=
    pow_le_pow_right₀ h_eval_eq_zero (Nat.le_add_right _ _)
  have hMg : Real.exp (bounded_height_framework.negation_vector M) ^ (triple_product_height_and_lattice_definitions N q t) ≤ Real.exp (bounded_height_framework.negation_vector M) ^ (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t) :=
    pow_le_pow_right₀ h_eval_eq_zero (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (bounded_height_framework.negation_vector M) ^ (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t) := one_le_pow₀ h_eval_eq_zero
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (linear_in_d_bound N q d t + 1) → a₃ ≤ (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) + 1 →
      a₄ ≤ max_house_of_matrix_entries B → a₅ ≤ Real.exp (bounded_height_framework.negation_vector M) ^ (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q
          t) → a₆ ≤ Real.exp (bounded_height_framework.negation_vector M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ complexity_bound_expression_polynomial_system_degree_bounds N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ h5_witness h_coord_height
    unfold complexity_bound_expression_polynomial_system_degree_bounds
    gcongr
  have hP1 : 1 ≤ complexity_bound_expression_polynomial_system_degree_bounds N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      spectrum_map_composition_2 hD1 analytic_approx hH hM1 h_one_le_exp
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show poly_house_sum_house_and_log_height_properties (X (case_sum_type.n ρ i b) - X (case_sum_type.case_2 ρ) * matrix_row_poly (𝓞 F) B (h_lift_growth_bound ρ) i b : MvPolynomial
      (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞 F)) ≤ _
    have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (poly_house_sum_X_le (F := F) (case_sum_type.n ρ i b : case_sum_type N q
        d (squared_growth_rate_bound N t)))
      (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (case_sum_type.case_2 ρ : case_sum_type N q d (squared_growth_rate_bound N
          t)))
        (norm_of_polynomial_entry_bound (d := d) (r₁ := squared_growth_rate_bound N t) B (h_lift_growth_bound ρ) i b))
    have := hP N 1 1 (max_house_of_matrix_entries B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
        zero_le_one
      zero_le_one h_rank_function hD1 analytic_approx le_rfl hM1 h_one_le_exp
    exact hb.trans (by nlinarith)
  · show poly_house_sum_house_and_log_height_properties (X (case_sum_type.n' ρ) - X (case_sum_type.case_2 ρ) * X case_sum_type.sc_nnreal : MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N
      t)) (𝓞 F)) ≤ _
    have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (poly_house_sum_X_le (F := F) (case_sum_type.n' ρ : case_sum_type N q d
        (squared_growth_rate_bound N t)))
      (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (case_sum_type.case_2 ρ : case_sum_type N q d (squared_growth_rate_bound N
          t)))
        (poly_house_sum_X_le (F := F) (case_sum_type.sc_nnreal : case_sum_type N q d (squared_growth_rate_bound N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show poly_house_sum_house_and_log_height_properties (X case_sum_type.constant_1 - (∑ ρ : Fin d, X (case_sum_type.case_2 ρ)) ^ linear_in_d_bound N q d t * X case_sum_type.sc_nnreal :
        MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞 F)) ≤ _
      have hs : poly_house_sum_house_and_log_height_properties (∑ ρ : Fin d, X (case_sum_type.case_2 ρ) : MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞
          F)) ≤ d :=
        (poly_house_sum_finset_sum_le_house_and_log_height_properties _ _).trans ((Finset.sum_le_sum fun ρ _ => poly_house_sum_X_le _).trans (by
            simp))
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (poly_house_sum_X_le (F := F) (case_sum_type.constant_1 : case_sum_type N q d
          (squared_growth_rate_bound N t)))
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (polynomial_norm_bounds.norm_pow_le_pow_house_and_log_height_properties hs (linear_in_d_bound N q d t))
          (poly_house_sum_X_le (F := F) (case_sum_type.sc_nnreal : case_sum_type N q d (squared_growth_rate_bound N t))))
      have := hP 1 ((d : ℝ) ^ linear_in_d_bound N q d t) 1 1 1 1 zero_le_one (pow_nonneg
          moller_character_formula _) zero_le_one zero_le_one
        zero_le_one zero_le_one spectrum_map_composition_2 h_sigma_eval_sub analytic_approx hH hM1 h_one_le_exp
      exact hb.trans (by nlinarith)
    · show poly_house_sum_house_and_log_height_properties (X case_sum_type.constant_2 - X case_sum_type.constant_1 * ∏ g : index_type_q_r N q (squared_growth_rate_bound N t), X (case_sum_type.u g) ^
        sum_adjusted_bound N q t g :
        MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞 F)) ≤ _
      have hp : poly_house_sum_house_and_log_height_properties (∏ g : index_type_q_r N q (squared_growth_rate_bound N t), X (case_sum_type.u g) ^ sum_adjusted_bound N q t g :
          MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞 F)) ≤ 1 :=
        (poly_house_sum_finset_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => poly_house_sum_nonneg_house_and_log_height_properties _)
          (fun g _ => polynomial_norm_bounds.norm_X_pow_le_one_house_and_log_height_properties _ _))
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (poly_house_sum_X_le (F := F) (case_sum_type.constant_2 : case_sum_type N q d
          (squared_growth_rate_bound N t)))
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (case_sum_type.constant_1 : case_sum_type N q d (squared_growth_rate_bound N
            t))) hp)
      exact hb.trans (by nlinarith)
  · show poly_house_sum_house_and_log_height_properties (C (M : 𝓞 F) ^ squared_growth_rate_bound N t * matrix_row_poly (𝓞 F) B g.1 i b -
      X (case_sum_type.u g) ^ (g.2 i : ℕ) * X (case_sum_type.y' g i b) : MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞
          F)) ≤ _
    have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties
      (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (polynomial_norm_bounds.norm_pow_le_pow_house_and_log_height_properties
        (polynomial_norm_bounds.norm_const_le_exp (σ := case_sum_type N q d (squared_growth_rate_bound N t)) M) (squared_growth_rate_bound N t))
        (norm_of_polynomial_entry_bound (d := d) (r₁ := squared_growth_rate_bound N t) B g.1 i b))
      (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds
        (polynomial_norm_bounds.norm_X_pow_le_one_house_and_log_height_properties (F := F) (case_sum_type.u g : case_sum_type N q d (squared_growth_rate_bound N t)) (g.2 i : ℕ))
        (poly_house_sum_X_le (F := F) (case_sum_type.y' g i b : case_sum_type N q d (squared_growth_rate_bound N t))))
    have := hP N 1 1 (max_house_of_matrix_entries B) (Real.exp (bounded_height_framework.negation_vector M) ^ squared_growth_rate_bound N
        t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one h_rank_function hD1 analytic_approx le_rfl hMr h_one_le_exp
    have e : Real.exp (bounded_height_framework.negation_vector M) ^ squared_growth_rate_bound N t * (N * max_house_of_matrix_entries B) =
        (N : ℝ) * 1 * 1 * max_house_of_matrix_entries B * Real.exp (bounded_height_framework.negation_vector M) ^ squared_growth_rate_bound N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show poly_house_sum_house_and_log_height_properties ((∑ g : index_type_q_r N q (squared_growth_rate_bound N t), X (case_sum_type.A g) * group_product_poly (𝓞 F) (sum_adjusted_bound N q t) g) -
        C (M : 𝓞 F) ^ triple_product_height_and_lattice_definitions N q t : MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞 F)) ≤ _
      have hs : poly_house_sum_house_and_log_height_properties (∑ g : index_type_q_r N q (squared_growth_rate_bound N t), X (case_sum_type.A g) * group_product_poly (𝓞 F) (sum_adjusted_bound N q t)
          g :
          MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞 F)) ≤ scaled_power_bound_height_and_lattice_definitions N q t :=
        (poly_house_sum_finset_sum_le_house_and_log_height_properties _ _).trans ((Finset.sum_le_sum fun g _ =>
            variable_times_coeff_norm_le_one _ _).trans
          (by simp [scaled_power_bound_height_and_lattice_definitions, index_type_q_r, Fintype.card_prod, Fintype.card_fun]))
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties hs (polynomial_norm_bounds.norm_pow_le_pow_house_and_log_height_properties
        (polynomial_norm_bounds.norm_const_le_exp (σ := case_sum_type N q d (squared_growth_rate_bound N t)) M) (triple_product_height_and_lattice_definitions N q t))
      have h1 := hP 1 1 (scaled_power_bound_height_and_lattice_definitions N q t) 1 1 1 zero_le_one zero_le_one valuation_subring_integral_2 zero_le_one zero_le_one
          zero_le_one
        spectrum_map_composition_2 hD1 (by linarith) hH hM1 h_one_le_exp
      have h2 := hP 1 1 1 1 (Real.exp (bounded_height_framework.negation_vector M) ^ triple_product_height_and_lattice_definitions N q
          t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one spectrum_map_composition_2 hD1 analytic_approx hH hMg h_one_le_exp
      exact hb.trans (by nlinarith)
    · show poly_house_sum_house_and_log_height_properties (C (M₀ : 𝓞 F) * minor_det_poly (𝓞 F) j₁ - X case_sum_type.g * X case_sum_type.a : MvPolynomial (case_sum_type N q
        d (squared_growth_rate_bound N t)) (𝓞 F)) ≤ _
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (polynomial_norm_bounds.norm_const_le_exp (σ := case_sum_type N q d (squared_growth_rate_bound
            N t)) M₀)
          (norm_of_special_poly_bound (F := F) (q := q) (d := d) (r₁ := squared_growth_rate_bound N t) j₁))
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (case_sum_type.g : case_sum_type N q d (squared_growth_rate_bound N t)))
          (poly_house_sum_X_le (F := F) (case_sum_type.a : case_sum_type N q d (squared_growth_rate_bound N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (bounded_height_framework.negation_vector
          M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le h_factorial_le hD1 analytic_approx hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show poly_house_sum_house_and_log_height_properties (C (M₀ : 𝓞 F) * (minor_det_poly (𝓞 F) j₂ + C (pair_element : 𝓞 F) * minor_det_poly (𝓞 F) j₁) -
        X case_sum_type.g * X case_sum_type.var_four : MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞 F)) ≤ _
      have hx := polynomial_norm_bounds.norm_add_le_add_house_and_log_height_properties (norm_of_special_poly_bound (F := F) (q := q) (d := d)
          (r₁ := squared_growth_rate_bound N t) j₂)
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (p := (C (pair_element : 𝓞 F) : MvPolynomial (case_sum_type N q d (squared_growth_rate_bound N
            t)) (𝓞 F))) (a := (pair_element : ℝ))
          (by rw [poly_house_sum_C]; exact house_coe_le_nat (F := F) pair_element)
          (norm_of_special_poly_bound (F := F) (q := q) (d := d) (r₁ := squared_growth_rate_bound N t) j₁))
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (polynomial_norm_bounds.norm_const_le_exp (σ := case_sum_type N q d (squared_growth_rate_bound
            N t)) M₀) hx)
        (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (case_sum_type.g : case_sum_type N q d (squared_growth_rate_bound N t)))
          (poly_house_sum_X_le (F := F) (case_sum_type.var_four : case_sum_type N q d (squared_growth_rate_bound N t))))
      have := hP ((N - 1).factorial) ((pair_element : ℝ) + 1) 1 1 1 (Real.exp (bounded_height_framework.negation_vector
          M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le h_factorial_le h_deriv_bound_2 analytic_approx hH
            hM1 le_rfl
      have e : Real.exp (bounded_height_framework.negation_vector M₀) * (((N - 1).factorial : ℝ) + (pair_element : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((pair_element : ℝ) + 1) * 1 * 1 * 1 * Real.exp (bounded_height_framework.negation_vector M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show poly_house_sum_house_and_log_height_properties (X case_sum_type.var_six * X case_sum_type.a + X case_sum_type.var_seven * X case_sum_type.var_four - C (M₀ : 𝓞 F) : MvPolynomial
        (case_sum_type N q d (squared_growth_rate_bound N t)) (𝓞 F)) ≤ _
      have hb := polynomial_norm_bounds.norm_sub_le_add_house_and_log_height_properties (polynomial_norm_bounds.norm_add_le_add_house_and_log_height_properties
          (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (case_sum_type.var_six : case_sum_type N q d (squared_growth_rate_bound N
              t)))
            (poly_house_sum_X_le (F := F) (case_sum_type.a : case_sum_type N q d (squared_growth_rate_bound N t))))
          (polynomial_norm_bounds.norm_mul_le_mul_polynomial_norm_bounds (poly_house_sum_X_le (F := F) (case_sum_type.var_seven : case_sum_type N q d (squared_growth_rate_bound N
              t)))
            (poly_house_sum_X_le (F := F) (case_sum_type.var_four : case_sum_type N q d (squared_growth_rate_bound N t)))))
        (polynomial_norm_bounds.norm_const_le_exp (σ := case_sum_type N q d (squared_growth_rate_bound N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (bounded_height_framework.negation_vector M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le zmod_two_2 hD1 analytic_approx hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem complexity_bound_exponential_upper {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (M M₀ : ℤ) :
    2 * complexity_bound_expression_polynomial_system_degree_bounds N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((linear_in_d_bound N q d t + 1 : ℕ) : ℝ) * d +
      (((log_bound_height_and_lattice_definitions N q : ℕ) : ℝ) * 1 + (N : ℝ) * squared_growth_rate_bound N t) + Real.log (max_house_of_matrix_entries B) +
      ((squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t : ℕ) : ℝ) * bounded_height_framework.negation_vector M + bounded_height_framework.negation_vector M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have h_continuous_2 : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (linear_in_d_bound N q d t + 1) ≤ Real.exp (((linear_in_d_bound N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ log_bound_height_and_lattice_definitions N q := by
    have z_sub_x_ne_zero : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt z_sub_x_ne_zero (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) + 1 ≤ Real.exp (((log_bound_height_and_lattice_definitions N q : ℕ) : ℝ) * 1 + (N : ℝ) * squared_growth_rate_bound N t) := by
    have hr : ((squared_growth_rate_bound N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * squared_growth_rate_bound N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (squared_growth_rate_bound N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((squared_growth_rate_bound N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (squared_growth_rate_bound N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((log_bound_height_and_lattice_definitions N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ log_bound_height_and_lattice_definitions N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ log_bound_height_and_lattice_definitions N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) = q * ((squared_growth_rate_bound N t : ℝ) + 1) ^ N := by
        unfold scaled_power_bound_height_and_lattice_definitions; push_cast; ring
    rw [hn, Real.exp_add]
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((squared_growth_rate_bound N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((squared_growth_rate_bound N t : ℝ) + 1) ^ N := by
           nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : max_house_of_matrix_entries B ≤ Real.exp (Real.log (max_house_of_matrix_entries B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (max_norm_ge_one B))).ge
  have h_alg_indep_apply : 0 ≤ max_house_of_matrix_entries B := le_trans zero_le_one (max_norm_ge_one B)
  have hMk : Real.exp (bounded_height_framework.negation_vector M) ^ (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t) =
      Real.exp (((squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t : ℕ) : ℝ) * bounded_height_framework.negation_vector M) := (Real.exp_nat_mul _ _).symm
  unfold complexity_bound_expression_polynomial_system_degree_bounds
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (linear_in_d_bound N q d t + 1) * ((scaled_power_bound_height_and_lattice_definitions N q t : ℝ) + 1) *
         max_house_of_matrix_entries B *
        Real.exp (((squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t : ℕ) : ℝ) * bounded_height_framework.negation_vector M) * Real.exp (bounded_height_framework.negation_vector M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((linear_in_d_bound N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((log_bound_height_and_lattice_definitions N q : ℕ) : ℝ) * 1 + (N : ℝ) * squared_growth_rate_bound N t) * Real.exp (Real.log (max_house_of_matrix_entries
            B)) *
        Real.exp (((squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t : ℕ) : ℝ) * bounded_height_framework.negation_vector M) * Real.exp (bounded_height_framework.negation_vector M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def total_degree_parameter (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + power_of_four_bound N q t + squared_growth_rate_bound N t + quadratic_form_height_and_lattice_definitions N q d t + bound_expression_a N q d t + linear_in_d_bound N q d t + triple_product_height_and_lattice_definitions N q t +
    scaled_cubic N q d t + bound_expression_b N q d t + bound_expression_c N q d t u + recursive_sequence_height_and_lattice_definitions N q d t u (d + 1) + recurrence_term N q d t u (d +
        1) +
    bound_expression_d N q d t + scaled_power_bound_height_and_lattice_definitions N q t + 10

theorem degree_bound_to_eighth_power (N q d t u : ℕ) : grand_bound_to_the_eighth N q d t u = total_degree_parameter N q d t u ^ 8 := rfl

theorem total_degree_dominates_parameters (N q d t u : ℕ) :
    N ≤ total_degree_parameter N q d t u ∧ q ≤ total_degree_parameter N q d t u ∧ d ≤ total_degree_parameter N q d t u ∧ quadratic_form_height_and_lattice_definitions N q d t ≤ total_degree_parameter N q
        d t u ∧
      linear_in_d_bound N q d t ≤ total_degree_parameter N q d t u ∧ bound_expression_d N q d t ≤ total_degree_parameter N q d t u ∧ 10 ≤ total_degree_parameter N q d t u := by
  unfold total_degree_parameter
  omega

theorem degree_bound_power_inequality (N q d t u : ℕ) : 20 * total_degree_parameter N q d t u ^ 4 ≤ grand_bound_to_the_eighth N q d t u := by
  rw [degree_bound_to_eighth_power]
  have h := (total_degree_dominates_parameters N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ total_degree_parameter N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * total_degree_parameter N q d t u ^ 4 ≤ total_degree_parameter N q d t u ^ 4 * total_degree_parameter N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = total_degree_parameter N q d t u ^ 8 := by ring

end Field
end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
