import Proofs.minkowski_lattice_construction

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

private theorem house_triangle_inequality_algebraic_number_theory_minkowski_3 {F : Type} [Field F] [NumberField F] (x y : F) :
    house (x - y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _

private theorem size_L_at_least_one {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hs : good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ) : 1 ≤ Λ ∧ (r : ℝ) ≤ Λ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hdiff : 0 ≤ log_three_times_bound_plus_house F := by
    unfold log_three_times_bound_plus_house approximation_constant
    have he := Real.one_le_exp hdisc
    have modular_difference_expression_derivative : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h1 : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) := by
      nlinarith
    linarith [Real.log_nonneg h1]
  have h_sq_bound_2 : 4 ≤ Real.log (house_bound_algebraic_number_theory_minkowski F) := by
    unfold house_bound_algebraic_number_theory_minkowski
    rw [Real.log_exp]
    nlinarith [Real.log_nonneg hd]
  have h := hs.size.2.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor <;> linarith

private theorem evaluation_subtractive_algebraic_number_theory_minkowski {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : polynomial_evaluation_shift s (P - Q) = polynomial_evaluation_shift s P - polynomial_evaluation_shift s Q := by
  simp only [polynomial_evaluation_shift, map_sub]

private theorem eval_map_additive {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : polynomial_evaluation_shift s (P + Q) = polynomial_evaluation_shift s P + polynomial_evaluation_shift s Q := by
  simp only [polynomial_evaluation_shift, map_add]

private theorem bound_monotonicity_algebraic_number_theory_minkowski {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {a m : ℕ}
    {η : MvPolynomial (Fin r) (𝓞 F)} (ha : a ≤ m) (hB : B ≤ B') (h : coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m η B) :
    coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ a η B' :=
  fun μ hμ => (h μ (lt_of_lt_of_le hμ ha)).trans hB

private theorem mv_poly_bound_sub {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {m : ℕ}
    {η η' : MvPolynomial (Fin r) (𝓞 F)} (h : coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m η B) (h' : coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m η' B') :
    coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (η - η') (B + B') := by
  intro μ hμ
  rw [coeff_sub]
  have hsub : (((η.coeff μ - η'.coeff μ : 𝓞 F)) : F) = (η.coeff μ : F) - (η'.coeff μ : F) := by
    push_cast; rfl
  rw [hsub]
  calc house ((η.coeff μ : F) - (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree)
      ≤ (house (η.coeff μ : F) + house (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact house_triangle_inequality_algebraic_number_theory_minkowski_3 _ _
    _ = house (η.coeff μ : F) * Real.exp (ℓ * μ.degree)
        + house (η'.coeff μ : F) * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h μ hμ) (h' μ hμ)

private theorem norm_zero_poly {r : ℕ} {ℓ B : ℝ} (k : ℕ) (hB : 0 ≤ B) :
    bounded_degree_coeff_condition ℓ k (0 : MvPolynomial (Fin r) ℤ) B :=
  ⟨fun i => by simp [degreeOf_zero], fun μ => by simpa using hB⟩

private theorem mv_poly_bound_add {r : ℕ} {ℓ B B' B'' : ℝ} {k k' n : ℕ}
    {P P' : MvPolynomial (Fin r) ℤ} (h : bounded_degree_coeff_condition ℓ k P B) (h' : bounded_degree_coeff_condition ℓ k' P' B') (hk : k ≤ n)
    (hk' : k' ≤ n) (hB : B + B' ≤ B'') : bounded_degree_coeff_condition ℓ n (P + P') B'' := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans
    (max_le ((h.1 i).trans hk) ((h'.1 i).trans hk')), fun μ => ?_⟩
  have hc : (P + P').coeff μ = P.coeff μ + P'.coeff μ := by simp
  rw [hc, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact abs_add_le _ _
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
        + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
    _ ≤ B'' := hB

private theorem iterated_growth_comparison {m a r : ℕ} {Λ C : ℝ} (ham : a + 1 ≤ m) (hr : (r : ℝ) ≤ Λ)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) :
    C + Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) ≤
      Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by
  have h_a_plus_one_le : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := 2 * ((4 * a + 1 : ℕ) : ℝ) * r + 70 * ((a : ℝ) + 1) ^ 2 * Λ with hX
  clear_value X
  have h_log_height_nonneg_4 : 0 ≤ X := by rw [hX]; push_cast; positivity
  have hmul : Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C)
      = Real.exp X * C := by rw [hX, Real.exp_add]; ring
  rw [hmul]
  have h2 : (2 : ℝ) ≤ Real.exp Λ := by linarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr hΛ]
  have h_max_bound_2 : X + Λ ≤ 80 * (m : ℝ) ^ 2 * Λ := by
    rw [hX]; push_cast
    have h1 : 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * Λ := by
      have : 2 * (4 * (a : ℝ) + 1) ≤ 8 * m := by linarith
      calc 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * r := by gcongr
        _ ≤ 8 * m * Λ := by gcongr
    have h2' : 70 * ((a : ℝ) + 1) ^ 2 * Λ ≤ 70 * (m : ℝ) ^ 2 * Λ := by
      have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
      have h_norm_nonzero : 0 ≤ Λ := by linarith
      nlinarith
    have h3 : 8 * (m : ℝ) * Λ + Λ ≤ 9 * (m : ℝ) ^ 2 * Λ := by
      have : 8 * (m : ℝ) + 1 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have valuation_compat_4 : 0 ≤ C := by linarith
  have he1 : 1 ≤ Real.exp X := Real.one_le_exp h_log_height_nonneg_4
  calc C + Real.exp X * C ≤ 2 * Real.exp X * C := by nlinarith
    _ ≤ Real.exp Λ * Real.exp X * C := by gcongr
    _ = Real.exp (X + Λ) * C := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by gcongr

private theorem main_approximation_theorem_algebraic_number_theory_minkowski (hN : polynomial_evaluation_bounds_2) (hS : approximation_step_one_algebraic_number_theory_minkowski) {F : Type} [Field F]
    [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ} (hs : good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ) :
    ∀ n a : ℕ, a + n = m → ∀ (Q : MvPolynomial (Fin r) ℤ) (C : ℝ), 1 ≤ C →
      polynomial_truncation_agreement a (polynomial_evaluation_shift s Q) 0 → coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s Q) C →
      ∃ R, polynomial_truncation_agreement m (polynomial_evaluation_shift s R) (polynomial_evaluation_shift s Q) ∧
        bounded_degree_coeff_condition ℓ (4 * m) R (n * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * C) := by
  obtain ⟨hΛ, hr⟩ := size_L_at_least_one hs
  have hD : 1 ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := Real.one_le_exp (by positivity)
  intro n
  induction n with
  | zero =>
    intro a ha Q C hC hQ _
    simp only [add_zero] at ha
    subst ha
    refine ⟨0, fun μ hμ => ?_, norm_zero_poly _ (by simp)⟩
    rw [hQ μ hμ]
    simp [polynomial_evaluation_shift]
  | succ n ih =>
    intro a ha Q C hC hQ h_coeff_zero_eq_2
    have ham : a + 1 ≤ m := by omega
    obtain ⟨P', h_lift_result_8, valuation_bound_6⟩ := hS F r a s ℓ Λ C hs hC Q hQ (bound_monotonicity_algebraic_number_theory_minkowski ham le_rfl h_coeff_zero_eq_2)
    have h_sum_eq_10 := (hN F r (4 * a + 1) 0 m s ℓ (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) 0
      hs.house_bound_by_infinite_places_place_valuation_product_bounds).1 P' valuation_bound_6
    have hQ' : coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s (Q - P')) (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C) := by
      rw [evaluation_subtractive_algebraic_number_theory_minkowski]
      exact bound_monotonicity_algebraic_number_theory_minkowski le_rfl (iterated_growth_comparison ham hr hΛ hC) (mv_poly_bound_sub h_coeff_zero_eq_2 h_sum_eq_10)
    have trunc_agreement : polynomial_truncation_agreement (a + 1) (polynomial_evaluation_shift s (Q - P')) 0 := by
      intro μ hμ
      rw [evaluation_subtractive_algebraic_number_theory_minkowski, coeff_sub, h_lift_result_8 μ hμ, sub_self]
      simp
    obtain ⟨R, h_inductive_r, h_eventually_bound_2⟩ := ih (a + 1) (by omega) (Q - P') _
      (one_le_mul_of_one_le_of_one_le hD hC) trunc_agreement hQ'
    refine ⟨R + P', fun μ hμ => ?_, mv_poly_bound_add h_eventually_bound_2 valuation_bound_6 le_rfl (by omega) ?_⟩
    · have hc : (polynomial_evaluation_shift s R + polynomial_evaluation_shift s P').coeff μ
          = (polynomial_evaluation_shift s R).coeff μ + (polynomial_evaluation_shift s P').coeff μ := by simp
      rw [eval_map_additive, hc, h_inductive_r μ hμ, evaluation_subtractive_algebraic_number_theory_minkowski, coeff_sub, sub_add_cancel]
    · have hE : Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := by
        have h_a_plus_one_le : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
        have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
        gcongr
        norm_num
      have h_clearable_product : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) :=
        le_self_pow₀ hD (by omega)
      have valuation_compat_4 : 0 ≤ C := by linarith
      have e_le_c := mul_le_mul_of_nonneg_right (hE.trans h_clearable_product) valuation_compat_4
      calc (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
            + Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C
          ≤ (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C
            + Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            have hp : (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n
                * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
                = (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by ring
            linarith
        _ = ((n + 1 : ℕ) : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            push_cast; ring

private theorem exp_sum_inequality {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤
      Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_norm_nonzero : 0 ≤ Λ := by linarith
  have house_pow_le_pow_house : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m = Real.exp (80 * (m : ℝ) ^ 3 * Λ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have tau_eval_bound : (m : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  set Y := 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ with hY
  clear_value Y
  have hA : Real.exp (3 * m * Λ) ≤ Real.exp Y := by
    rw [hY]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3]
  have hB : (m : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤ Real.exp Y := by
    rw [house_pow_le_pow_house, hY, show 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ
      = m * Λ + 80 * (m : ℝ) ^ 3 * Λ + 10 * m * Λ by ring, Real.exp_add, Real.exp_add]
    gcongr
  have hC : Y + m * Λ ≤ 200 * (m : ℝ) ^ 3 * Λ := by
    rw [hY]
    have : 12 * (m : ℝ) ≤ 120 * (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  calc Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ)
      ≤ 2 * Real.exp Y := by linarith
    _ ≤ Real.exp (m * Λ) * Real.exp Y := by gcongr
    _ = Real.exp (Y + m * Λ) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by gcongr

theorem main_result_instance_1_algebraic_number_theory_minkowski_3 : prop_implication_f_algebraic_number_theory_minkowski := by
  intro hN hS h_contradiction_3 F _ _ r m s ℓ Λ B hs hB P hP
  obtain ⟨hΛ, -⟩ := size_L_at_least_one hs
  obtain ⟨P₀, h_p_exists_3, h_poly_shift⟩ := h_contradiction_3 F r m s ℓ Λ B hs hB (polynomial_evaluation_shift s P) hP
  have hQ : coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s (P - P₀)) (Real.exp (10 * m * Λ)) := by
    rw [evaluation_subtractive_algebraic_number_theory_minkowski]; exact h_p_exists_3
  have eval_sum_result_2 : 1 ≤ Real.exp (10 * m * Λ) := Real.one_le_exp (by positivity)
  obtain ⟨R, h_inductive_r, h_eventually_bound_2⟩ := main_approximation_theorem_algebraic_number_theory_minkowski hN hS hs m 0 (zero_add m) (P - P₀) _ eval_sum_result_2
    (fun μ hμ => absurd hμ (Nat.not_lt_zero _)) hQ
  refine ⟨P₀ + R, fun μ hμ => ?_, mv_poly_bound_add h_poly_shift h_eventually_bound_2 (by omega) le_rfl ?_⟩
  · have hc : (polynomial_evaluation_shift s P₀ + polynomial_evaluation_shift s R).coeff μ
        = (polynomial_evaluation_shift s P₀).coeff μ + (polynomial_evaluation_shift s R).coeff μ := by simp
    rw [eval_map_additive, hc, h_inductive_r μ hμ, evaluation_subtractive_algebraic_number_theory_minkowski, coeff_sub, add_sub_cancel]
  · linarith [exp_sum_inequality (m := m) hΛ]

theorem main_result_instance_2_algebraic_number_theory_minkowski : prop_implication_f_algebraic_number_theory_minkowski := main_result_instance_1_algebraic_number_theory_minkowski_3

end bounded_height_framework.algebraic_number_theory_minkowski
