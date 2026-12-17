module
public import Proofs.mahler_measure_lattice_reduction
public import Proofs.theta_series_summability_3

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex bounded_height_framework.gaussian_theta_transformations.theta_series_summability_2

variable {g : ℕ}

private theorem matrix_dot_product_bound {c : ℝ} (hc : 0 < c) (Z : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i l, c * |Z i l| ≤ d i) (m k : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    c * |int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Z *ᵥ int_to_real_embedding_theta_series_summability_3 k| ≤ g * ∑ i, |(m i : ℝ)| * d i := by
  have inner : ∀ i, c * |∑ l, Z i l * (k l : ℝ)| ≤ g * d i := by
    intro i
    calc c * |∑ l, Z i l * (k l : ℝ)| ≤ c * ∑ l, |Z i l * (k l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
      _ = ∑ l, c * |Z i l| * |(k l : ℝ)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [abs_mul]; ring
      _ ≤ ∑ _l : Fin g, d i := Finset.sum_le_sum fun l _ =>
          (mul_le_of_le_one_right (by positivity) (hk l)).trans (one_point_weighted_sum_probabilistic_independence_bounds i l)
      _ = g * d i := by simp
  simp only [dotProduct, mulVec, int_to_real_embedding_theta_series_summability_3]
  calc c * |∑ i, (m i : ℝ) * ∑ l, Z i l * (k l : ℝ)|
      ≤ c * ∑ i, |(m i : ℝ) * ∑ l, Z i l * (k l : ℝ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
    _ = ∑ i, |(m i : ℝ)| * (c * |∑ l, Z i l * (k l : ℝ)|) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [abs_mul]; ring
    _ ≤ ∑ i, |(m i : ℝ)| * (g * d i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inner i) (abs_nonneg _)
    _ = g * ∑ i, |(m i : ℝ)| * d i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem imaginary_part_quadratic_lower_bound_gaussian_theta_transformations_3 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : imaginary_part_lower_bound_condition c τ) {M : ℕ} (combined_geometry_hyp : 4 * g ≤ M * c ^ 2) (m k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    M ^ 2 * c ^ 2 * squared_norm_int_vector m / 2 ≤ int_to_real_embedding_theta_series_summability_3 (k + (M : ℤ) • m) ⬝ᵥ τ.map Complex.im *ᵥ
      int_to_real_embedding_theta_series_summability_3 (k + (M : ℤ) • m) - int_to_real_embedding_theta_series_summability_3 k ⬝ᵥ τ.map Complex.im *ᵥ int_to_real_embedding_theta_series_summability_3 k := by
  set Y := τ.map Complex.im with hY
  have boolean_component_weight : int_to_real_embedding_theta_series_summability_3 (k + (M : ℤ) • m) = int_to_real_embedding_theta_series_summability_3 k + (M : ℝ) • int_to_real_embedding_theta_series_summability_3 m := by
    funext j; simp [int_to_real_embedding_theta_series_summability_3]
  have exp_nilpotent_intertiner : int_to_real_embedding_theta_series_summability_3 (k + (M : ℤ) • m) ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 (k + (M : ℤ) • m) - int_to_real_embedding_theta_series_summability_3 k ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 k =
      M * (int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Yᵀ *ᵥ int_to_real_embedding_theta_series_summability_3 k) + M * (int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 k) +
        M ^ 2 * (int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 m) := by
    have hX1 : int_to_real_embedding_theta_series_summability_3 k ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 m = int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Yᵀ *ᵥ int_to_real_embedding_theta_series_summability_3 k := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    rw [boolean_component_weight]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hX1]
    ring
  have moller_character_formula : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (h.1 i)
  have hb1 := matrix_dot_product_bound hc Yᵀ (fun i => (τ i i).im)
    (fun i l => by simpa [hY, abs_sub_comm] using (h.2.1 l i).trans (min_le_right _ _)) m k hk
  have hb2 := matrix_dot_product_bound hc Y (fun i => (τ i i).im)
    (fun i l => by simpa [hY] using (h.2.1 i l).trans (min_le_left _ _)) m k hk
  set T := ∑ i, (τ i i).im * int_to_real_embedding_theta_series_summability_3 m i ^ 2 with hT
  have hT' : ∑ i, |(m i : ℝ)| * (τ i i).im ≤ T := by
    refine Finset.sum_le_sum fun i _ => ?_
    have : |(m i : ℝ)| ≤ int_to_real_embedding_theta_series_summability_3 m i ^ 2 := by
      simp only [int_to_real_embedding_theta_series_summability_3]
      rcases eq_or_ne (m i) 0 with h0 | h0
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        rw [← sq_abs]; nlinarith
    nlinarith [moller_character_formula i]
  have hQ : c * T ≤ int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 m := h.2.2.1 (int_to_real_embedding_theta_series_summability_3 m)
  have hTS : c * squared_norm_int_vector m ≤ T := by
    rw [hT, squared_norm_int_vector, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [int_to_real_embedding_theta_series_summability_3]
    nlinarith [h.1 i, sq_nonneg (m i : ℝ)]
  have valuation_subring_integral : 0 ≤ T := le_trans (mul_nonneg hc.le (squared_norm_nonneg_theta_series_summability_3 m)) hTS
  rw [exp_nilpotent_intertiner]
  have omega1_relation : (0 : ℝ) ≤ M := M.cast_nonneg
  have e1 := abs_le.1 (show |int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Yᵀ *ᵥ int_to_real_embedding_theta_series_summability_3 k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb1.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have e2 := abs_le.1 (show |int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb2.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have key : M ^ 2 * c ^ 3 * squared_norm_int_vector m / 2 ≤ c * (M * (int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Yᵀ *ᵥ int_to_real_embedding_theta_series_summability_3 k) +
      M * (int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 k) + M ^ 2 * (int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 m)) := by
    have f1 : c * (M * (int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Yᵀ *ᵥ int_to_real_embedding_theta_series_summability_3 k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e1.1 (mul_nonneg hc.le omega1_relation)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have f2 : c * (M * (int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e2.1 (mul_nonneg hc.le omega1_relation)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have l_fixes_vector_c : c * (M ^ 2 * (int_to_real_embedding_theta_series_summability_3 m ⬝ᵥ Y *ᵥ int_to_real_embedding_theta_series_summability_3 m)) ≥ M ^ 2 * c * (c * T) := by
      have := mul_le_mul_of_nonneg_left hQ (mul_nonneg hc.le (sq_nonneg (M : ℝ)))
      linarith
    have bracket_mul_vec_commute_phi : 2 * (M * g * T) ≤ M ^ 2 * c ^ 2 * T / 2 := by
      have := mul_le_mul_of_nonneg_right combined_geometry_hyp (mul_nonneg omega1_relation valuation_subring_integral)
      nlinarith
    have bracket_c_a_zero : M ^ 2 * c ^ 3 * squared_norm_int_vector m ≤ M ^ 2 * c ^ 2 * T := by
      have := mul_le_mul_of_nonneg_left hTS (mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg c))
      nlinarith
    nlinarith
  rw [show M ^ 2 * c ^ 3 * squared_norm_int_vector m / 2 = c * (M ^ 2 * c ^ 2 * squared_norm_int_vector m / 2) by ring] at key
  exact le_of_mul_le_mul_left key hc

private theorem exp_decay_inequality_gaussian_theta_transformations_2 {a : ℝ} (ha : 0 < a) {M S : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S) :
    M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S))) ≤
      2 * Real.exp a / (a ^ 2 * M ^ 2) * (S * Real.exp (-(a * S))) := by
  have h1 : Real.exp (-(a * (M ^ 2 * S))) ≤
      Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ (M ^ 2 - 1) * (S - 1) := mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  have h2 : M ^ 2 * Real.exp (-(a * M ^ 2)) ≤ 2 / (a ^ 2 * M ^ 2) := by
    have hf := Real.pow_div_factorial_le_exp (a * M ^ 2) (by positivity) 2
    norm_num at hf
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hS0 : 0 ≤ S * Real.exp (-(a * S)) := by positivity
  calc M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S)))
      ≤ M ^ 2 * S * (Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp a * (M ^ 2 * Real.exp (-(a * M ^ 2))) * (S * Real.exp (-(a * S))) := by ring
    _ ≤ Real.exp a * (2 / (a ^ 2 * M ^ 2)) * (S * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hS0
    _ = _ := by ring

private theorem integer_shift_injective {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) :
    Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
  intro m m' hm
  funext j
  have := congrFun hm j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
  exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this

private theorem norm_at_least_one_for_nonzero {m : Fin g → ℤ} (hm : m ≠ 0) : 1 ≤ squared_norm_int_vector m := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(m j : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
  have := component_sq_le_norm_sq m j
  rw [← sq_abs] at this
  nlinarith

private theorem norm_shift_upper_bound_gaussian_theta_transformations {M : ℕ} (k m : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    squared_norm_int_vector (k + (M : ℤ) • m) ≤ 2 * g + 2 * M ^ 2 * squared_norm_int_vector m := by
  have h : ∀ j, (((k + (M : ℤ) • m) j : ℤ) : ℝ) ^ 2 ≤ 2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2 := by
    intro j
    have transfer_prop_a : ((k j : ℝ)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hk j, abs_nonneg (k j : ℝ)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    nlinarith [sq_nonneg ((k j : ℝ) - M * m j)]
  calc squared_norm_int_vector (k + (M : ℤ) • m) ≤ ∑ j : Fin g, (2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun j _ => h j
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, squared_norm_int_vector]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem summable_series_from_tau {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : imaginary_part_lower_bound_condition c τ) (C : ℂ) (t : Option (upper_triangle_indices g)) :
    Summable fun n => moment_weight t n * (theta_quadratic_form τ n * C) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded
    (((polynomial_gaussian_summable 0 ha).add (polynomial_gaussian_summable 1 ha)).mul_right ‖C‖) fun n => ?_
  have hg : ‖theta_quadratic_form τ n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * squared_norm_int_vector n)) := by
    simpa [root_of_unity_norm] using reciprocal_difference_bound hc h (M := 1) 0 n
  rw [norm_mul, norm_mul]
  calc ‖moment_weight t n‖ * (‖theta_quadratic_form τ n‖ * ‖C‖)
      ≤ (1 + squared_norm_int_vector n) * (Real.exp (-(Real.pi * c ^ 2 * squared_norm_int_vector n)) * ‖C‖) :=
        mul_le_mul (moment_weight_bound t n) (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
          (by positivity) (by linarith [squared_norm_nonneg_theta_series_summability_3 n])
    _ = _ := by ring

private theorem approximation_error_bound_gaussian_theta_transformations_2 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : imaginary_part_lower_bound_condition c τ) {M : ℕ} (hM1 : 1 ≤ M) (combined_geometry_hyp : 4 * g ≤ M * c ^ 2) (k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) (t : Option (upper_triangle_indices g)) :
    ‖shifted_theta_series_theta_series_summability_3 M τ k t - moment_weight t k‖ ≤ (2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) /
      ((Real.pi * c ^ 2 / 2) ^ 2 * M ^ 2)) *
        ∑' m : Fin g → ℤ, squared_norm_int_vector m ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * squared_norm_int_vector m)) := by
  set a := Real.pi * c ^ 2 / 2 with a_norm_sq
  have ha : 0 < a := by positivity
  set C : ℂ := cexp (-(Real.pi * I * (int_to_complex_embedding_theta_series_summability_3 k ⬝ᵥ τ *ᵥ int_to_complex_embedding_theta_series_summability_3 k))) with hC
  have hsum : Summable fun m : Fin g → ℤ =>
      moment_weight t (k + (M : ℤ) • m) * (theta_quadratic_form τ (k + (M : ℤ) • m) * C) :=
    (summable_series_from_tau hc h C t).comp_injective (integer_shift_injective (M := M) (by omega) k)
  have h_m_ge_one : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  rw [shifted_theta_series_theta_series_summability_3, ← hC, hsum.tsum_eq_add_tsum_ite 0]
  have h0 : theta_quadratic_form τ k * C = 1 := by
    rw [theta_quadratic_form, hC, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [smul_zero, add_zero, h0, mul_one, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((polynomial_gaussian_summable 1 ha).hasSum.mul_left _) fun m => ?_
  split_ifs with hm
  · rw [norm_zero]
    have : 0 ≤ squared_norm_int_vector m ^ 1 * Real.exp (-(a * squared_norm_int_vector m)) := by
      have := squared_norm_nonneg_theta_series_summability_3 m; positivity
    positivity
  · have hS := norm_at_least_one_for_nonzero hm
    have hnorm : ‖theta_quadratic_form τ (k + (M : ℤ) • m) * C‖ ≤ Real.exp (-(a * (M ^ 2 * squared_norm_int_vector m))) := by
      rw [norm_mul, gaussian_norm_formula_theta_series_summability_3, hC, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
      have hasFDeriv_re_of_hasDerivAt : (-(Real.pi * I * (int_to_complex_embedding_theta_series_summability_3 k ⬝ᵥ τ *ᵥ int_to_complex_embedding_theta_series_summability_3 k))).re =
          Real.pi * (int_to_real_embedding_theta_series_summability_3 k ⬝ᵥ τ.map Complex.im *ᵥ int_to_real_embedding_theta_series_summability_3 k) := by
        rw [← imaginary_part_quadratic_form_theta_series_summability_3]; simp [Complex.mul_re]
      rw [hasFDeriv_re_of_hasDerivAt]
      have := imaginary_part_quadratic_lower_bound_gaussian_theta_transformations_3 hc h combined_geometry_hyp m k hk
      rw [a_norm_sq]
      nlinarith [Real.pi_pos]
    have coefficients_realizable_as_mvpolynomials : ‖moment_weight t (k + (M : ℤ) • m)‖ ≤ (2 * g + 3) * (M ^ 2 * squared_norm_int_vector m) := by
      have h1 := moment_weight_bound t (k + (M : ℤ) • m)
      have h2 := norm_shift_upper_bound_gaussian_theta_transformations (M := M) k m hk
      have h3 : 1 ≤ (M : ℝ) ^ 2 * squared_norm_int_vector m := by nlinarith
      have h4 : (0 : ℝ) ≤ g := g.cast_nonneg
      nlinarith
    rw [norm_mul]
    calc ‖moment_weight t (k + (M : ℤ) • m)‖ * ‖theta_quadratic_form τ (k + (M : ℤ) • m) * C‖
        ≤ (2 * g + 3) * (M ^ 2 * squared_norm_int_vector m) * Real.exp (-(a * (M ^ 2 * squared_norm_int_vector m))) :=
          mul_le_mul coefficients_realizable_as_mvpolynomials hnorm (norm_nonneg _) (by positivity)
      _ = (2 * g + 3) * ((M : ℝ) ^ 2 * squared_norm_int_vector m * Real.exp (-(a * (M ^ 2 * squared_norm_int_vector m)))) := by ring
      _ ≤ (2 * g + 3) *
            (2 * Real.exp a / (a ^ 2 * M ^ 2) * (squared_norm_int_vector m * Real.exp (-(a * squared_norm_int_vector m)))) :=
          mul_le_mul_of_nonneg_left (exp_decay_inequality_gaussian_theta_transformations_2 ha h_m_ge_one hS) (by positivity)
      _ = _ := by ring

private def second_order_difference (F : (Fin g → ℤ) → ℂ) : Option (upper_triangle_indices g) → ℂ
  | none => F 0
  | some p => if p.1.1 = p.1.2 then F (Pi.single p.1.1 1) - F 0 else
      F (Pi.single p.1.1 1 + Pi.single p.1.2 1) - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) +
        F 0

private theorem second_difference_commutes_with_sum {β : Type} [Fintype β] (w : (Fin g → ℤ) → β → ℂ) (R : β → ℂ)
    (s : Option (upper_triangle_indices g)) :
    ∑ b, second_order_difference (fun k => w k b) s * R b = second_order_difference (fun k => ∑ b, w k b * R b) s := by
  cases s with
  | none => rfl
  | some p =>
    simp only [second_order_difference]
    split_ifs
    · simp [sub_mul, Finset.sum_sub_distrib]
    · simp [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem single_entry_bounded_by_one (i l : Fin g) : |((Pi.single i 1 : Fin g → ℤ) l : ℝ)| ≤ 1 := by
  by_cases h : l = i
  · subst h; simp
  · simp [h]

private theorem second_difference_lipschitz (F G : (Fin g → ℤ) → ℂ) {ε : ℝ}
    (hFG : ∀ k : Fin g → ℤ, (∀ l, |(k l : ℝ)| ≤ 1) → ‖F k - G k‖ ≤ ε)
    (s : Option (upper_triangle_indices g)) : ‖second_order_difference F s - second_order_difference G s‖ ≤ 4 * ε := by
  have h0 := hFG 0 (fun l => by simp)
  have hε : 0 ≤ ε := (norm_nonneg _).trans h0
  cases s with
  | none => simp only [second_order_difference]; linarith
  | some p =>
    have h1 := hFG _ (single_entry_bounded_by_one p.1.1)
    simp only [second_order_difference]
    split_ifs with hp
    · calc ‖F (Pi.single p.1.1 1) - F 0 - (G (Pi.single p.1.1 1) - G 0)‖
          = ‖(F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) - (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε := (norm_sub_le _ _).trans (add_le_add h1 h0)
        _ ≤ 4 * ε := by linarith
    · have h2 := hFG _ (single_entry_bounded_by_one p.1.2)
      have h3 := hFG (Pi.single p.1.1 1 + Pi.single p.1.2 1) fun l => by
        by_cases hl : l = p.1.1
        · subst hl; simp [hp]
        · by_cases hl' : l = p.1.2
          · subst hl'; simp [hl]
          · simp [hl, hl']
      set x : Fin g → ℤ := Pi.single p.1.1 1 + Pi.single p.1.2 1
      calc ‖F x - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) + F 0 -
            (G x - G (Pi.single p.1.1 1) - G (Pi.single p.1.2 1) + G 0)‖
          = ‖(F x - G x) - (F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) -
              (F (Pi.single p.1.2 1) - G (Pi.single p.1.2 1)) + (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε + ε + ε := by
            refine (norm_add_le _ _).trans (add_le_add ?_ h0)
            refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
            exact (norm_sub_le _ _).trans (add_le_add h3 h1)
        _ = 4 * ε := by ring

private theorem second_difference_of_delta (s t : Option (upper_triangle_indices g)) :
    second_order_difference (fun k => moment_weight t k) s = if s = t then 1 else 0 := by
  cases s with
  | none =>
    cases t with
    | none => simp [second_order_difference, moment_weight]
    | some q => simp [second_order_difference, moment_weight]
  | some p =>
    obtain ⟨⟨i, j⟩, hij⟩ := p
    cases t with
    | none =>
      simp only [second_order_difference, moment_weight, Option.elim]
      split_ifs <;> simp_all
    | some q =>
      obtain ⟨⟨i', j'⟩, hij'⟩ := q
      simp only [second_order_difference, moment_weight, Option.elim, Option.some.injEq, Subtype.mk.injEq,
        Prod.mk.injEq]
      by_cases h : i = j
      · subst h
        by_cases h1 : i' = i <;> by_cases h2 : j' = i <;>
          simp [h1, h2] <;> order
      · simp only [h, ite_false]
        have hlt : i < j := lt_of_le_of_ne hij h
        by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> by_cases h3 : i' = j <;>
          by_cases h4 : j' = i <;> simp [h1, h2, h3, h4, h, Ne.symm h] <;>
          order

private theorem exists_nonsingular_selection {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (R : β → ι → ℂ) (A : ι → β → ℂ)
    (h : (Matrix.of fun s t => ∑ b, A s b * R b t).det ≠ 0) :
    ∃ f : ι → β, (Matrix.of fun s t => R (f s) t).det ≠ 0 := by
  by_contra! hcon
  apply h
  have hrows : (Matrix.of fun s t => ∑ b, A s b * R b t) = fun s => ∑ b, A s b • R b := by
    funext s t
    simp [Finset.sum_apply]
  rw [hrows]
  change Matrix.detRowAlternating (fun s => ∑ b, A s b • R b) = 0
  have h1 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_sum
    (fun s b => A s b • R b)
  simp only [AlternatingMap.coe_multilinearMap] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h2 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_smul_univ
    (fun s => A s (r s)) (fun s => R (r s))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  have h3 : Matrix.detRowAlternating (fun s => R (r s)) = 0 := hcon r
  rw [h2, h3, smul_zero]

theorem frame_nonvanishing_with_explicit_bound :
    height_discriminant_degree_bounds.frame_bound_concrete := by
  intro g c hc M hM τ _ h_main_bound_2
  classical
  set a := Real.pi * c ^ 2 / 2 with a_norm_sq
  have ha : 0 < a := by positivity
  set K := ∑' m : Fin g → ℤ, squared_norm_int_vector m ^ 1 * Real.exp (-(a * squared_norm_int_vector m)) with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun m => by have := squared_norm_nonneg_theta_series_summability_3 m; positivity
  have h_intersection_eq : K = height_discriminant_degree_bounds.gaussian_lattice_sum_height_discriminant_degree_bounds g c := by
    simp only [hK, height_discriminant_degree_bounds.gaussian_lattice_sum_height_discriminant_degree_bounds, pow_one, squared_norm_int_vector, a_norm_sq]
  set D := (2 * g + 3) * (2 * Real.exp a / a ^ 2) * K with hD
  have hD0 : 0 ≤ D := by positivity
  set N := Fintype.card (Option (upper_triangle_indices g)) with hN
  set M₁ := height_discriminant_degree_bounds.frame_bound_formula g c with h_frame_bound
  have h_pos_zero_two : M₁ = ⌊4 * g / c ^ 2 + 4 * (N + 1) * D + 1⌋₊ + 1 := by
    rw [h_frame_bound, height_discriminant_degree_bounds.frame_bound_formula, hD, h_intersection_eq, a_norm_sq, hN]
  have hM₁ : 4 * g / c ^ 2 + 4 * (N + 1) * D + 1 < (M₁ : ℝ) := by
    rw [h_pos_zero_two]
    exact_mod_cast Nat.lt_floor_add_one _
  have hMr : (M₁ : ℝ) ≤ M := by exact_mod_cast hM
  have alg_elem_in_bot_over_alg_closed : 0 ≤ 4 * (g : ℝ) / c ^ 2 := by positivity
  have h_nonneg_product_13 : 0 ≤ 4 * ((N : ℝ) + 1) * D := by positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have omega1_relation : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have combined_geometry_hyp : 4 * (g : ℝ) ≤ M * c ^ 2 := by
    have : 4 * (g : ℝ) / c ^ 2 ≤ M := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  set ε := D / M with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_epsilon_bound : 4 * ε * (N + 1) < 1 := by
    rw [hε, show 4 * (D / M) * (N + 1) = 4 * (N + 1) * D / M by ring, div_lt_one (by linarith)]
    linarith
  set A : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ :=
    Matrix.of fun s t => ∑ b, second_order_difference (fun k => shifted_lattice_term M τ k b) s * theta_or_moment_theta omega1_relation τ b t
    with hA
  have hentry : ∀ s t, ‖A s t - (if s = t then 1 else 0)‖ ≤ 4 * ε := by
    intro s t
    rw [hA, Matrix.of_apply, second_difference_commutes_with_sum, ← second_difference_of_delta]
    refine second_difference_lipschitz _ _ (fun k hk => ?_) s
    rw [sum_theta_coefficient_identity hc h_main_bound_2 omega1_relation]
    refine (approximation_error_bound_gaussian_theta_transformations_2 hc h_main_bound_2 (by exact_mod_cast omega1_relation) combined_geometry_hyp k hk t).trans ?_
    have m_le_m_sq : (M : ℝ) ≤ M ^ 2 := by nlinarith
    calc _ = D / (M : ℝ) ^ 2 := by
          simp only [hD, hK, a_norm_sq]
          field_simp
      _ ≤ ε := div_le_div_of_nonneg_left hD0 (by positivity) m_le_m_sq
  have differentiability_of_matrix_determinant : A.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun s => ?_
    have hoff : ∀ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ 4 * ε := by
      intro t ht
      have := hentry s t
      have kernel_nonzero : s ≠ t := (Finset.ne_of_mem_erase ht).symm
      simpa only [kernel_nonzero, ite_false, sub_zero] using this
    have hdiag : 1 - 4 * ε ≤ ‖A s s‖ := by
      have := hentry s s
      simp only [ite_true] at this
      have h2 := norm_sub_norm_le (1 : ℂ) (A s s)
      rw [norm_sub_rev] at this
      simp only [norm_one] at h2
      linarith
    calc ∑ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ ∑ _t ∈ Finset.univ.erase s, 4 * ε :=
          Finset.sum_le_sum hoff
      _ = (N - 1 : ℝ) * (4 * ε) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), nsmul_eq_mul,
            Finset.card_univ, ← hN]
          have : 1 ≤ N := Fintype.card_pos
          push_cast [this]
          ring
      _ < 1 - 4 * ε := by nlinarith
      _ ≤ ‖A s s‖ := hdiag
  obtain ⟨f, hf⟩ := exists_nonsingular_selection (fun b t => theta_or_moment_theta omega1_relation τ b t)
    (fun s b => second_order_difference (fun k => shifted_lattice_term M τ k b) s) differentiability_of_matrix_determinant
  exact ⟨fun s => (zero_map_fin_M omega1_relation, f s), hf⟩

end bounded_height_framework.gaussian_theta_transformations
