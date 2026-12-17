module
public import Proofs.symplectic_theta_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.theta_series_summability_2

open Matrix Complex

def squared_norm_int_vector {g : ℕ} (n : Fin g → ℤ) : ℝ := ∑ i, ((n i : ℝ)) ^ 2

theorem squared_norm_nonneg_theta_series_summability_3 {g : ℕ} (n : Fin g → ℤ) : 0 ≤ squared_norm_int_vector n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gaussian_summable_over_int {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-(a * (n : ℝ) ^ 2)) := by
  have hg : Summable fun n : ℕ => Real.exp (-(a * (n : ℝ))) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos ha)
    simpa [mul_comm, neg_mul, mul_neg] using this
  have hb : ∀ n : ℕ, Real.exp (-(a * ((n : ℤ) : ℝ) ^ 2)) ≤ Real.exp (-(a * (n : ℝ))) := by
    intro n
    apply Real.exp_le_exp.2
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    push_cast
    nlinarith
  apply Summable.of_nat_of_neg
  · exact hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hb
  · refine hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    simpa using hb n

theorem product_summable_over_int_tuples (φ : ℤ → ℝ) (h0 : ∀ n, 0 ≤ φ n) (hφ : Summable φ) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ i, φ (n i)
  | 0 => Summable.of_finite
  | g + 1 => by
    have ih := product_summable_over_int_tuples φ h0 hφ g
    rw [← (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ)).summable_iff]
    have := hφ.mul_of_nonneg ih h0 (fun n => Finset.prod_nonneg fun i _ => h0 _)
    refine this.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem polynomial_gaussian_summable {g : ℕ} (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : Fin g → ℤ => squared_norm_int_vector n ^ p * Real.exp (-(a * squared_norm_int_vector n)) := by
  have hs := (product_summable_over_int_tuples _ (fun _ => (Real.exp_pos _).le)
    (gaussian_summable_over_int (half_pos ha)) g).mul_left ((p.factorial : ℝ) / (a / 2) ^ p)
  refine hs.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (squared_norm_nonneg_theta_series_summability_3 n) _)
    (Real.exp_pos _).le) fun n => ?_
  have hS := squared_norm_nonneg_theta_series_summability_3 n
  have H_product_rule : ∏ i, Real.exp (-(a / 2 * ((n i : ℤ) : ℝ) ^ 2)) = Real.exp (-(a / 2 * squared_norm_int_vector n)) := by
    rw [← Real.exp_sum, squared_norm_int_vector, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [H_product_rule]
  have hf := Real.pow_div_factorial_le_exp (a / 2 * squared_norm_int_vector n) (by positivity) p
  have hfp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hfp, mul_pow] at hf
  have main_implication_one_holds_number_theoretic_transfer : 0 < (a / 2) ^ p := by positivity
  have e1 : Real.exp (-(a * squared_norm_int_vector n)) * Real.exp (a / 2 * squared_norm_int_vector n) =
      Real.exp (-(a / 2 * squared_norm_int_vector n)) := by rw [← Real.exp_add]; ring_nf
  rw [div_mul_eq_mul_div, le_div_iff₀ main_implication_one_holds_number_theoretic_transfer]
  calc squared_norm_int_vector n ^ p * Real.exp (-(a * squared_norm_int_vector n)) * (a / 2) ^ p
      = ((a / 2) ^ p * squared_norm_int_vector n ^ p) * Real.exp (-(a * squared_norm_int_vector n)) := by ring
    _ ≤ (Real.exp (a / 2 * squared_norm_int_vector n) * p.factorial) * Real.exp (-(a * squared_norm_int_vector n)) :=
        mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = p.factorial * Real.exp (-(a / 2 * squared_norm_int_vector n)) := by rw [← e1]; ring

variable {g : ℕ}

def int_to_complex_embedding_theta_series_summability_3 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

def int_to_real_embedding_theta_series_summability_3 (n : Fin g → ℤ) : Fin g → ℝ := fun j => (n j : ℝ)

def theta_quadratic_form (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (Real.pi * I * (int_to_complex_embedding_theta_series_summability_3 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_theta_series_summability_3 n))

def additive_character (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) : ℂ :=
  cexp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M))

def zero_map_fin_M {M : ℕ} (hM : 0 < M) : Fin g → Fin M := fun _ => ⟨0, hM⟩

theorem component_sq_le_norm_sq (n : Fin g → ℤ) (i : Fin g) : ((n i : ℝ)) ^ 2 ≤ squared_norm_int_vector n :=
  Finset.single_le_sum (f := fun i => ((n i : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem product_le_norm_sq (n : Fin g → ℤ) (i j : Fin g) :
    |(n i : ℝ) * n j| ≤ squared_norm_int_vector n := by
  have h1 := component_sq_le_norm_sq n i
  have h2 := component_sq_le_norm_sq n j
  rw [abs_mul]
  nlinarith [sq_nonneg (|(n i : ℝ)| - |(n j : ℝ)|), sq_abs (n i : ℝ), sq_abs (n j : ℝ)]

theorem imaginary_part_quadratic_form_theta_series_summability_3 (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    (int_to_complex_embedding_theta_series_summability_3 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_theta_series_summability_3 n).im = int_to_real_embedding_theta_series_summability_3 n ⬝ᵥ τ.map Complex.im *ᵥ int_to_real_embedding_theta_series_summability_3 n := by
  simp [int_to_complex_embedding_theta_series_summability_3, int_to_real_embedding_theta_series_summability_3, dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

theorem gaussian_norm_formula_theta_series_summability_3 (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    ‖theta_quadratic_form τ n‖ = Real.exp (-(Real.pi * (int_to_real_embedding_theta_series_summability_3 n ⬝ᵥ τ.map Complex.im *ᵥ int_to_real_embedding_theta_series_summability_3 n))) := by
  rw [theta_quadratic_form, Complex.norm_exp, ← imaginary_part_quadratic_form_theta_series_summability_3]
  congr 1
  simp [Complex.mul_re]

theorem root_of_unity_norm (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖additive_character M b n‖ = 1 := by
  have : 2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M) =
      ((2 * Real.pi * ∑ j, (n j : ℝ) * ((b j : ℕ) / M) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [additive_character, this, Complex.norm_exp_ofReal_mul_I]

theorem imaginary_part_lower_bound_theta_series_summability_3 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : imaginary_part_lower_bound_condition c τ) (n : Fin g → ℤ) :
    c ^ 2 * squared_norm_int_vector n ≤ int_to_real_embedding_theta_series_summability_3 n ⬝ᵥ τ.map Complex.im *ᵥ int_to_real_embedding_theta_series_summability_3 n := by
  have h3 := h.2.2.1 (int_to_real_embedding_theta_series_summability_3 n)
  refine le_trans ?_ h3
  rw [squared_norm_int_vector, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.1 i
  simp only [int_to_real_embedding_theta_series_summability_3]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg (n i : ℝ))) hc.le
  linarith [show c ^ 2 * (n i : ℝ) ^ 2 = c * (c * (n i : ℝ) ^ 2) by ring]

theorem theta_series_decomposition_theta_series_summability_3 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → Fin M) :
    theta_series_zero_linear_term M τ (zero_map_fin_M hM, b) = ∑' n, theta_quadratic_form τ n * additive_character M b n := by
  unfold theta_series_zero_linear_term theta_series_with_shift_gaussian_theta_transformations_3
  congr 1
  funext n
  rw [theta_quadratic_form, additive_character, ← Complex.exp_add]
  simp [zero_map_fin_M, int_to_complex_embedding_theta_series_summability_3, dotProduct]
  rfl

theorem single_matrix_dot_mul (v w : Fin g → ℂ) (i j : Fin g) :
    v ⬝ᵥ Matrix.single i j 1 *ᵥ w = v i * w j := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and]

theorem quadratic_form_perturbation (τ : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangle_indices g) (t : ℂ)
    (n : Fin g → ℤ) :
    int_to_complex_embedding_theta_series_summability_3 n ⬝ᵥ (τ + t • symmetric_single_entry_matrix p) *ᵥ int_to_complex_embedding_theta_series_summability_3 n =
      int_to_complex_embedding_theta_series_summability_3 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_theta_series_summability_3 n + t * (2 * (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    symmetric_single_entry_matrix, Matrix.add_mulVec, dotProduct_add, single_matrix_dot_mul, single_matrix_dot_mul]
  simp only [int_to_complex_embedding_theta_series_summability_3]
  push_cast
  ring

theorem gaussian_fourier_product_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : imaginary_part_lower_bound_condition c τ) {M : ℕ} (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖theta_quadratic_form τ n * additive_character M b n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * squared_norm_int_vector n)) := by
  rw [norm_mul, root_of_unity_norm, mul_one, gaussian_norm_formula_theta_series_summability_3, Real.exp_le_exp]
  have := imaginary_part_lower_bound_theta_series_summability_3 hc h n
  nlinarith [Real.pi_pos]

theorem weighted_theta_series_decomposition {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : imaginary_part_lower_bound_condition c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M) (p : upper_triangle_indices g) :
    theta_derivative_in_modular_direction M τ (zero_map_fin_M hM, b) p =
      ∑' n, (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ) * (theta_quadratic_form τ n * additive_character M b n) := by
  set N : (Fin g → ℤ) → ℝ := fun n => (n p.1.1 : ℝ) * n p.1.2 with hN
  set A : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (int_to_complex_embedding_theta_series_summability_3 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_theta_series_summability_3 n) with hA
  set B : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (2 * (N n : ℂ)) with hB
  set F : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * additive_character M b n with hF
  set F' : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * B n * additive_character M b n
    with hF'
  have h_sum_elim_eq : (fun t : ℂ => theta_series_zero_linear_term M (τ + t • symmetric_single_entry_matrix p) (zero_map_fin_M hM, b)) =
      fun t => ∑' n, F n t := by
    funext t
    rw [theta_series_decomposition_theta_series_summability_3]
    congr 1
    funext n
    simp only [hF, hA, hB, hN, theta_quadratic_form, quadratic_form_perturbation]
    congr 2
    ring
  set r : ℝ := c ^ 2 / 4 with hr
  have hr0 : 0 < r := by positivity
  have hderiv : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, HasDerivAt (F n) (F' n y) y := by
    intro n y _
    have := (((hasDerivAt_id y).const_mul (B n)).const_add (A n)).cexp.mul_const (additive_character M b n)
    simpa [hF, hF'] using this
  have hbound : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, ‖F' n y‖ ≤
      2 * Real.pi * (squared_norm_int_vector n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * squared_norm_int_vector n))) := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    have h_factorial_bound_3 : |N n| ≤ squared_norm_int_vector n := product_le_norm_sq n _ _
    have ideal_restriction_norm_bound := imaginary_part_lower_bound_theta_series_summability_3 hc h n
    have abs_im_le_r : |y.im| ≤ r := (Complex.abs_im_le_norm y).trans hy.le
    have hnB : ‖B n‖ = 2 * Real.pi * |N n| := by
      simp [hB, Complex.norm_real, abs_of_pos Real.pi_pos]
      ring
    have hasFDeriv_re_of_hasDerivAt : (A n + B n * y).re = -(Real.pi * (int_to_real_embedding_theta_series_summability_3 n ⬝ᵥ τ.map Complex.im *ᵥ int_to_real_embedding_theta_series_summability_3 n)) -
        2 * Real.pi * N n * y.im := by
      rw [← imaginary_part_quadratic_form_theta_series_summability_3]
      simp [hA, hB, Complex.mul_re, Complex.mul_im]
      ring
    rw [hF', norm_mul, norm_mul, root_of_unity_norm, mul_one, Complex.norm_exp, hasFDeriv_re_of_hasDerivAt, hnB]
    have exp_nilpotent_intertiner : Real.exp (-(Real.pi * (int_to_real_embedding_theta_series_summability_3 n ⬝ᵥ τ.map Complex.im *ᵥ int_to_real_embedding_theta_series_summability_3 n)) -
        2 * Real.pi * N n * y.im) ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * squared_norm_int_vector n)) := by
      rw [Real.exp_le_exp]
      have h1 : -(N n * y.im) ≤ |N n| * r := by
        have := abs_mul (N n) y.im
        have := neg_abs_le (N n * y.im)
        nlinarith [abs_nonneg (N n), abs_nonneg y.im]
      have h2 : |N n| * r ≤ squared_norm_int_vector n * r := mul_le_mul_of_nonneg_right h_factorial_bound_3 hr0.le
      rw [hr] at h2
      have h3 := mul_le_mul_of_nonneg_left ideal_restriction_norm_bound Real.pi_pos.le
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) Real.pi_pos.le
      nlinarith [Real.pi_pos]
    rw [pow_one]
    calc Real.exp (-(Real.pi * (int_to_real_embedding_theta_series_summability_3 n ⬝ᵥ τ.map Complex.im *ᵥ int_to_real_embedding_theta_series_summability_3 n)) - 2 * Real.pi * N n * y.im)
          * (2 * Real.pi * |N n|)
        ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * squared_norm_int_vector n)) * (2 * Real.pi * squared_norm_int_vector n) :=
          mul_le_mul exp_nilpotent_intertiner (by nlinarith [Real.pi_pos]) (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum : Summable fun n : Fin g → ℤ => 2 * Real.pi *
      (squared_norm_int_vector n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * squared_norm_int_vector n))) :=
    (polynomial_gaussian_summable 1 (by positivity)).mul_left _
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ n, F n 0 = theta_quadratic_form τ n * additive_character M b n := by
    intro n; simp [hF, hA, theta_quadratic_form]
  have hs0 : Summable fun n => F n 0 := by
    refine Summable.of_norm_bounded (polynomial_gaussian_summable 0 (a := Real.pi * c ^ 2) (by positivity))
      fun n => ?_
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, pow_zero, one_mul]
    exact gaussian_fourier_product_bound hc h b n
  have hd := hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hderiv hbound (Metric.mem_ball_self hr0) hs0
    (Metric.mem_ball_self hr0)
  rw [theta_derivative_in_modular_direction, h_sum_elim_eq, hd.deriv, ← tsum_div_const]
  congr 1
  funext n
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  rw [div_eq_iff hpi]
  simp only [hF', hB, hA, theta_quadratic_form, mul_zero, add_zero]
  ring

theorem geometric_sum_roots_of_unity_theta_series_summability_3 {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ β : Fin M, cexp (2 * Real.pi * I * (d * ((β : ℕ) : ℂ) / M)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := cexp (2 * Real.pi * I * (d / M)) with hζ
  have house_pow_le_pow_house : ∀ β : ℕ, cexp (2 * Real.pi * I * (d * (β : ℂ) / M)) = ζ ^ β := by
    intro β
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [house_pow_le_pow_house]
  rw [Fin.sum_univ_eq_sum_range (fun β => ζ ^ β)]
  split_ifs with hd
  · obtain ⟨e, he⟩ := hd
    have : ζ = 1 := by
      rw [hζ, he]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * I * (M * e / M) = e * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I e
    simp [this]
  · have h1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨e, he⟩ := h1
      apply hd
      refine ⟨e, ?_⟩
      have h2 : (d : ℂ) = M * e := by
        have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
          exact_mod_cast Real.pi_ne_zero
        field_simp at he
        linear_combination he
      exact_mod_cast h2
    have h3 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul,
        show (M : ℂ) * (2 * Real.pi * I * (d / M)) = d * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq h1, h3, sub_self, zero_div]

theorem multidim_orthogonality {M : ℕ} (hM : 0 < M) (k n : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
        additive_character M b n = if ∀ j, (M : ℤ) ∣ n j - k j then (M : ℂ) ^ g else 0 := by
  have h1 : ∀ b : Fin g → Fin M,
      cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) * additive_character M b n =
        ∏ j, cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / M)) := by
    intro b
    rw [additive_character, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [h1]
  rw [← Fintype.prod_sum (fun j (β : Fin M) =>
    cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((β : ℕ) : ℂ) / M)))]
  simp only [geometric_sum_roots_of_unity_theta_series_summability_3 hM]
  rw [Finset.prod_ite_zero]
  simp

def moment_weight (t : Option (upper_triangle_indices g)) (n : Fin g → ℤ) : ℂ :=
  t.elim 1 fun p => (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)

def theta_or_moment_theta {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → Fin M)
    (t : Option (upper_triangle_indices g)) : ℂ :=
  t.elim (theta_series_zero_linear_term M τ (zero_map_fin_M hM, b)) fun p => theta_derivative_in_modular_direction M τ (zero_map_fin_M hM, b) p

def shifted_lattice_term (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (b : Fin g → Fin M) : ℂ :=
  cexp (-(Real.pi * I * (int_to_complex_embedding_theta_series_summability_3 k ⬝ᵥ τ *ᵥ int_to_complex_embedding_theta_series_summability_3 k))) / (M : ℂ) ^ g *
    cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M)))

def shifted_theta_series_theta_series_summability_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (t : Option (upper_triangle_indices g)) : ℂ :=
  ∑' m : Fin g → ℤ, moment_weight t (k + (M : ℤ) • m) *
    (theta_quadratic_form τ (k + (M : ℤ) • m) * cexp (-(Real.pi * I * (int_to_complex_embedding_theta_series_summability_3 k ⬝ᵥ τ *ᵥ int_to_complex_embedding_theta_series_summability_3 k))))

theorem moment_weight_bound (t : Option (upper_triangle_indices g)) (n : Fin g → ℤ) :
    ‖moment_weight t n‖ ≤ 1 + squared_norm_int_vector n := by
  cases t with
  | none => simp [moment_weight, squared_norm_nonneg_theta_series_summability_3]
  | some p =>
    simp only [moment_weight, Option.elim, Complex.norm_real, Real.norm_eq_abs]
    linarith [product_le_norm_sq n p.1.1 p.1.2]

theorem weighted_summability {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : imaginary_part_lower_bound_condition c τ) {M : ℕ} (b : Fin g → Fin M) (t : Option (upper_triangle_indices g)) :
    Summable fun n => moment_weight t n * (theta_quadratic_form τ n * additive_character M b n) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded ((polynomial_gaussian_summable 0 ha).add (polynomial_gaussian_summable 1 ha))
    fun n => ?_
  rw [norm_mul]
  calc ‖moment_weight t n‖ * ‖theta_quadratic_form τ n * additive_character M b n‖
      ≤ (1 + squared_norm_int_vector n) * Real.exp (-(Real.pi * c ^ 2 * squared_norm_int_vector n)) :=
        mul_le_mul (moment_weight_bound t n) (gaussian_fourier_product_bound hc h b n) (norm_nonneg _)
          (by linarith [squared_norm_nonneg_theta_series_summability_3 n])
    _ = _ := by ring

theorem theta_series_expansion_theta_series_summability_3 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : imaginary_part_lower_bound_condition c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M)
    (t : Option (upper_triangle_indices g)) :
    theta_or_moment_theta hM τ b t = ∑' n, moment_weight t n * (theta_quadratic_form τ n * additive_character M b n) := by
  cases t with
  | none => simp [theta_or_moment_theta, moment_weight, theta_series_decomposition_theta_series_summability_3]
  | some p => exact weighted_theta_series_decomposition hc h hM b p

theorem sum_theta_coefficient_identity {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : imaginary_part_lower_bound_condition c τ) {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Option (upper_triangle_indices g)) :
    ∑ b, shifted_lattice_term M τ k b * theta_or_moment_theta hM τ b t = shifted_theta_series_theta_series_summability_3 M τ k t := by
  have hM' : (M : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  set C : ℂ := cexp (-(Real.pi * I * (int_to_complex_embedding_theta_series_summability_3 k ⬝ᵥ τ *ᵥ int_to_complex_embedding_theta_series_summability_3 k))) with hC
  simp only [theta_series_expansion_theta_series_summability_3 hc h hM]
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun b _ => (weighted_summability hc h b t).mul_left _]
  have h1 : ∀ n, ∑ b, shifted_lattice_term M τ k b * (moment_weight t n * (theta_quadratic_form τ n * additive_character M b n))
      = if ∀ j, (M : ℤ) ∣ n j - k j then moment_weight t n * (theta_quadratic_form τ n * C) else 0 := by
    intro n
    have h2 : ∑ b, shifted_lattice_term M τ k b * (moment_weight t n * (theta_quadratic_form τ n * additive_character M b n)) =
        moment_weight t n * theta_quadratic_form τ n * (C / (M : ℂ) ^ g) *
          ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
            additive_character M b n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [shifted_lattice_term, hC]
      ring
    rw [h2, multidim_orthogonality hM]
    split_ifs
    · field_simp
    · simp
  simp only [h1]
  have hinj : Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
    intro m m' hm
    funext j
    have := congrFun hm j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
    exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this
  rw [shifted_theta_series_theta_series_summability_3, ← hinj.tsum_eq]
  · refine tsum_congr fun m => ?_
    have hd : ∀ j, (M : ℤ) ∣ (k + (M : ℤ) • m) j - k j := fun j => ⟨m j, by simp⟩
    simp only [hd, implies_true, ite_true, hC]
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases hd : ∀ j, (M : ℤ) ∣ n j - k j
    · refine ⟨fun j => (n j - k j) / M, ?_⟩
      funext j
      simp [Int.mul_ediv_cancel' (hd j)]
    · simp only [hd, ite_false, ne_eq, not_true_eq_false] at hn

end bounded_height_framework.gaussian_theta_transformations.theta_series_summability_2
