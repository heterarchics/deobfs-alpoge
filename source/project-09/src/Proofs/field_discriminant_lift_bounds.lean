import Proofs.growth_tower_bounds

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open NumberField Height MvPolynomial Module

namespace matrix_side_implication

theorem log_discriminant_nonneg_field_lift_inequalities (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem witt_pairing_nonneg {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ defect_sum_over_finite_places β Λ x := by
  unfold defect_sum_over_finite_places
  apply finsum_nonneg
  intro w
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem monotone_in_second_argument {q m m' : ℕ} (h : m ≤ m') : power_tower_exp q m ≤ power_tower_exp q m' := by
  unfold power_tower_exp power_tower_base
  gcongr

theorem lift_lower_bound_product (e : ℕ → ℕ) (n : ℕ) :
    (n + 1) * tower_exp_bound_height_bound_growth_functions (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) (shifted_poly_bound_height_bound_growth_functions n)) ≤ ratio_mod_p e n := by
  unfold ratio_mod_p
  omega

theorem lift_lower_bound_cubic_field_lift_inequalities (e : ℕ → ℕ) (n : ℕ) : shifted_poly_bound_height_bound_growth_functions n + 1 + 8 * (n + 1) ^ 3 ≤ ratio_mod_p e n := by
  unfold ratio_mod_p
  omega

theorem lift_lower_bound_with_sum (e : ℕ → ℕ) {n N : ℕ} (hN : N ≤ n) :
    shifted_poly_bound_height_bound_growth_functions n + 1 + power_tower_exp 3 (N + 2) * (N + 1) ≤ ratio_mod_p e n := by
  have h : power_tower_exp 3 (N + 2) * (N + 1) ≤ power_tower_exp 3 (n + 2) * (n + 1) :=
    Nat.mul_le_mul (monotone_in_second_argument (by omega)) (by omega)
  unfold ratio_mod_p
  omega

theorem real_inequality_qrh_le {h r q t R c m : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hh : 0 ≤ h) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (H : q * r * h ≤ t * h + R + q / m * c) : (r - t) * h ≤ R + c := by
  have h1 : q * ((r - t) * h) ≤ R + q / m * c := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq) ht) hh]
  have h2 : q / m * c ≤ q * c := mul_le_mul_of_nonneg_right (div_le_self (by linarith) hm) hc
  have h3 : R ≤ q * R := by nlinarith [mul_nonneg (sub_nonneg.2 hq) hR]
  have h4 : q * ((r - t) * h) ≤ q * (R + c) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

theorem real_inequality_ah_le_SY {a h n I X Y S : ℝ} (ha : a ≤ n) (hn : 0 ≤ n) (hh : 0 ≤ h) (hI : h ≤ I * X) (hX : 0 ≤ X)
    (hXY : X ≤ Y) (hI0 : 0 ≤ I) (hS : (n + 1) * I ≤ S) : a * h ≤ S * Y := by
  have h1 : a * h ≤ n * h := mul_le_mul_of_nonneg_right ha hh
  have h2 : n * h ≤ n * (I * X) := mul_le_mul_of_nonneg_left hI hn
  have h3 : (n + 1) * I * X ≤ S * X := mul_le_mul_of_nonneg_right hS hX
  have h4 : S * X ≤ S * Y := mul_le_mul_of_nonneg_left hXY (by nlinarith)
  nlinarith [mul_nonneg hI0 hX]

theorem lift_preserves_property_A (hS : main_development) (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : main_height_bound_statement_height_bound_growth_functions_3 zero_and_unit_vectors 𝒟 e B C) : main_height_inequality_hypothesis zero_and_unit_vectors 𝒟 (ratio_mod_p e) (lift e B) (lift e C) := by
  intro n ι τ F _ _ _ _ Λ ρ s z hd hp hι hτ hρ hm hW hk hΛ hz hA
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have h_delta_bound_3 : 0 ≤ log_height_of_polynomial_family ρ := logHeight_nonneg _
  have h_sigma_exists_2 : 0 ≤ log_height_of_polynomial_family s.σ := logHeight_nonneg _
  have hP := witt_pairing_nonneg (fun _ : τ => ()) Λ z
  have hD := log_discriminant_nonneg_field_lift_inequalities F
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have valuation_compat_3 : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast s.pos
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have final_assembly_result : (s.k / s.m : ℝ) ≤ n := by
    rw [div_le_iff₀ (by linarith)]
    have : (s.k : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have h_bound_27 : (0 : ℝ) ≤ (shifted_poly_bound_height_bound_growth_functions n : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ 8 * ((n : ℝ) + 1) ^ 3 := by positivity
  rcases hL n ι τ F Λ ρ z hd hp (by omega) (by omega)
      (fun i => let ⟨δ, hδ, h⟩ := hρ i; ⟨δ, by omega, h⟩) hΛ hz with hI | ⟨q, y, hq, hy, hli, homogeneous_submodule_as_span⟩
  · have hS1 : ((n : ℝ) + 1) * (tower_exp_bound_height_bound_growth_functions (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) (shifted_poly_bound_height_bound_growth_functions n)) : ℝ) ≤ ratio_mod_p e n := by
      exact_mod_cast lift_lower_bound_product e n
    have := real_inequality_ah_le_SY (a := (s.k / s.m - 1 / (n + 1) : ℝ)) (by linarith) quadratic_form_real_part_nonnegativity h0 hI (add_nonneg h_delta_bound_3 moller_character_formula)
      (Y := log_height_of_polynomial_family ρ + log_height_of_polynomial_family s.σ + finrank ℚ F) (by linarith) (Nat.cast_nonneg _) hS1
    linarith
  · have hH := hS n ι τ F Λ ρ s z q y hτ hm hW hΛ hA hy hli
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hS2 : ((shifted_poly_bound_height_bound_growth_functions n : ℝ) + 1 + 8 * ((n : ℝ) + 1) ^ 3) ≤ ratio_mod_p e n := by
      exact_mod_cast lift_lower_bound_cubic_field_lift_inequalities e n
    have key := real_inequality_qrh_le (r := (s.k / s.m : ℝ)) (c := log_height_of_polynomial_family s.σ) integral_valued_implies_bounded_denominator hm1 h0
      (R := ((shifted_poly_bound_height_bound_growth_functions n : ℝ) + 1) * log_height_of_polynomial_family ρ + defect_sum_over_finite_places (fun _ => ()) Λ z +
        lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F) +
        8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F)
      (by have := mul_nonneg (add_nonneg h_bound_27 zero_le_one) h_delta_bound_3; have := mul_nonneg hn3 moller_character_formula; linarith) h_sigma_exists_2 height_of_finite_family_nonneg (by
          rw [mul_div_assoc] at hH
          linarith)
    have a1 : ((shifted_poly_bound_height_bound_growth_functions n : ℝ) + 1) * log_height_of_polynomial_family ρ ≤ ratio_mod_p e n * log_height_of_polynomial_family ρ :=
      mul_le_mul_of_nonneg_right (by linarith) h_delta_bound_3
    have a2 : log_height_of_polynomial_family s.σ ≤ ratio_mod_p e n * log_height_of_polynomial_family s.σ :=
      le_mul_of_one_le_left h_sigma_exists_2 (by linarith)
    have a3 : 8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F ≤ ratio_mod_p e n * finrank ℚ F :=
      mul_le_mul_of_nonneg_right (by linarith) moller_character_formula
    linarith

theorem lift_preserves_property_B (h_theta_diff : three_variable_height_bound) (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : main_height_bound_statement_height_bound_growth_functions_3 zero_and_unit_vectors 𝒟 e B C) : generalized_height_bound_height_bound_growth_functions zero_and_unit_vectors 𝒟 (ratio_mod_p e) (lift e B) (lift e C) := by
  intro n N F _ _ Λ G z hd hp hN hG aeval_homogeneous_scaling_span_integrality_transcendence hΛ hz
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have h_min_spec : 0 ≤ log_height_of_polynomial_family (fun _ : Unit => G) := logHeight_nonneg _
  have hP := witt_pairing_nonneg (fun _ : Fin 3 => ()) (Λ : Set (Fin 3)) z
  have hD := log_discriminant_nonneg_field_lift_inequalities F
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have valuation_compat_3 : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_n_inl : (N : ℝ) ≤ n := by exact_mod_cast hN
  have card_le_three_2 : (Λ.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ Λ
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  rcases hL n Unit (Fin 3) F (Λ : Set (Fin 3)) (fun _ => G) z hd (hp.imp id fun h => by simp [h])
      (by simp) (by simp) (fun _ => ⟨N, by omega, hG⟩) (fun l hl => hΛ l hl) (fun _ => hz) with
    hI | ⟨q, y, hq, hy, hli, homogeneous_submodule_as_span⟩
  · have hS1 : ((n : ℝ) + 1) * (tower_exp_bound_height_bound_growth_functions (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) (shifted_poly_bound_height_bound_growth_functions n)) : ℝ) ≤ ratio_mod_p e n := by
      exact_mod_cast lift_lower_bound_product e n
    have := real_inequality_ah_le_SY (a := (N - 3 + Λ.card - 1 / (n + 1) : ℝ)) (by linarith) quadratic_form_real_part_nonnegativity h0 hI (add_nonneg h_min_spec moller_character_formula)
      (Y := log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F) le_rfl (Nat.cast_nonneg _) hS1
    linarith
  · obtain ⟨integral_valued_implies_bounded_denominator, hHL⟩ := h_theta_diff N F Λ G z q y hG aeval_homogeneous_scaling_span_integrality_transcendence hΛ hz hq hy hli
    have q_ne_zero_x : (q : ℝ) = 1 := by exact_mod_cast integral_valued_implies_bounded_denominator
    rw [q_ne_zero_x] at homogeneous_submodule_as_span
    have hK : (((shifted_poly_bound_height_bound_growth_functions n + 1 + power_tower_exp 3 (N + 2) * (N + 1) : ℕ)) : ℝ) ≤ ratio_mod_p e n := by
      exact_mod_cast lift_lower_bound_with_sum e hN
    push_cast at hK hHL
    have a1 : ((shifted_poly_bound_height_bound_growth_functions n : ℝ) + 1 + (power_tower_exp 3 (N + 2) : ℝ) * ((N : ℝ) + 1)) *
        (log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F) ≤
        ratio_mod_p e n * (log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F) :=
      mul_le_mul_of_nonneg_right hK (add_nonneg h_min_spec moller_character_formula)
    have a2 : (0 : ℝ) ≤ ((shifted_poly_bound_height_bound_growth_functions n : ℝ) + 1) * finrank ℚ F :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) moller_character_formula
    linarith

end matrix_side_implication

theorem final_height_inequality_derivation : matrix_side_implication := fun hS h_theta_diff zero_and_unit_vectors 𝒟 e B C hL =>
  ⟨matrix_side_implication.lift_preserves_property_A hS zero_and_unit_vectors 𝒟 e B C hL, matrix_side_implication.lift_preserves_property_B h_theta_diff zero_and_unit_vectors 𝒟 e B C hL⟩

end bounded_height_framework.decomposition_data_divisor_weight_renamings
