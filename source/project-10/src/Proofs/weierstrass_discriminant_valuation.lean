module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem weierstrass_variable_change_equivalence.symm {W W' : WeierstrassCurve ℤ_[p]} (h : weierstrass_variable_change_equivalence W W') :
    weierstrass_variable_change_equivalence W' W := by
  obtain ⟨r, s, t, rfl⟩ := h
  set C : VariableChange ℤ_[p] := ⟨1, r, s, t⟩
  have hu : C⁻¹.u = 1 := inv_one
  have hC : (⟨1, C⁻¹.r, C⁻¹.s, C⁻¹.t⟩ : VariableChange ℤ_[p]) = C⁻¹ := by rw [← hu]
  exact ⟨C⁻¹.r, C⁻¹.s, C⁻¹.t, by rw [hC, inv_smul_smul]⟩

private theorem weierstrass_variable_change_equivalence.equiv_preserves_discriminant {W W' : WeierstrassCurve ℤ_[p]} (h : weierstrass_variable_change_equivalence W W') :
    W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private theorem weierstrass_variable_change_equivalence.weierstrass_equivalence_preserves_c4 {W W' : WeierstrassCurve ℤ_[p]} (h : weierstrass_variable_change_equivalence W W') :
    W'.c₄ = W.c₄ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_c₄]

private theorem divisibility_conditions.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_level_rel : ℕ} (h : divisibility_conditions W j₁ j₂ j₃ j₄ h_level_rel)
    (h₁ : i₁ ≤ j₁ := by omega) (h₂ : i₂ ≤ j₂ := by omega) (h₃ : i₃ ≤ j₃ := by omega)
    (h₄ : i₄ ≤ j₄ := by omega) (h₆ : i₆ ≤ h_level_rel := by omega) :
    divisibility_conditions W i₁ i₂ i₃ i₄ i₆ :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1, (pow_dvd_pow _ h₃).trans h.2.2.1,
    (pow_dvd_pow _ h₄).trans h.2.2.2.1, (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem p_divides_a3_a4_a6_b2.reduction_mod_p_implies_divisibility {W : WeierstrassCurve ℤ_[p]} (h : p_divides_a3_a4_a6_b2 W) :
    (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨y₂, hb₂⟩⟩ := h
  have h_3 : W.b₄ = p * (2 * x₄ + W.a₁ * x₃) := by rw [b₄, h₃, h₄]; ring
  have coefficients_integral : W.b₆ = p * (p * x₃ ^ 2 + 4 * x₆) := by rw [b₆, h₃, h₆]; ring
  refine ⟨⟨-p * y₂ ^ 2 * W.b₈ - 8 * p ^ 2 * (2 * x₄ + W.a₁ * x₃) ^ 3 -
      27 * p * (p * x₃ ^ 2 + 4 * x₆) ^ 2 + 9 * p ^ 2 * y₂ * (2 * x₄ + W.a₁ * x₃) *
      (p * x₃ ^ 2 + 4 * x₆), ?_⟩, ⟨p * y₂ ^ 2 - 24 * (2 * x₄ + W.a₁ * x₃), ?_⟩⟩
  · rw [Δ, hb₂, h_3, coefficients_integral]; ring
  · rw [c₄, hb₂, h_3]; ring

private theorem divisibility_conditions.valuation_bound_implies_weierstrass_curve_modular_arithmetic {W : WeierstrassCurve ℤ_[p]}
    (h : divisibility_conditions W 1 1 2 2 3) : p_divides_a3_a4_a6_b2 W := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ :=
    divisibility_conditions.mono (i₁ := 1) (i₂ := 1) (i₃ := 1) (i₄ := 1) (i₆ := 1) h
  rw [pow_one] at h₁ h₂ h₃ h₄ h₆
  exact ⟨h₃, h₄, h₆, dvd_add (dvd_pow h₁ two_ne_zero) (h₂.mul_left 4)⟩

private theorem divisibility_conditions.valuation_bound_implies_b8_div {W : WeierstrassCurve ℤ_[p]}
    (h : divisibility_conditions W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₈ := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p ^ 2 * x₁ ^ 2 * x₆ + 4 * p * x₂ * x₆ - p ^ 2 * x₁ * x₃ * x₄ + p ^ 2 * x₂ * x₃ ^ 2 -
    p * x₄ ^ 2, ?_⟩
  rw [b₈, h₁, h₂, h₃, h₄, h₆]; ring

private theorem divisibility_conditions.b6_div_p3_from_j2j3j4j6 {W : WeierstrassCurve ℤ_[p]}
    (h : divisibility_conditions W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem divisibility_conditions.b6_div_p5_from_j2j3j4j6 {W : WeierstrassCurve ℤ_[p]}
    (h : divisibility_conditions W 1 2 3 3 5) : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem divisibility_conditions.disc_div_p7_from_j2j3j4j6 {W : WeierstrassCurve ℤ_[p]}
    (h : divisibility_conditions W 1 1 2 3 4) : (p : ℤ_[p]) ^ 7 ∣ weierstrass_discriminant_expr W := by
  obtain ⟨-, ⟨x₂, h₂⟩, -, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p * x₂ ^ 2 * x₄ ^ 2 - 4 * p ^ 2 * x₄ ^ 3 - 4 * x₂ ^ 3 * x₆ + 18 * p * x₂ * x₄ * x₆ -
    27 * p * x₆ ^ 2, ?_⟩
  rw [weierstrass_discriminant_expr, h₂, h₄, h₆]; ring

private def valuation_level (W : WeierstrassCurve ℤ_[p]) : ℕ → Prop
  | 0 => True
  | 1 => p_divides_a3_a4_a6_b2 W
  | 2 => p_divides_a3_a4_a6_b2 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | 3 => p_divides_a3_a4_a6_b2 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | 4 => divisibility_conditions W 1 1 2 2 3
  | 5 => divisibility_conditions W 1 1 2 3 4
  | 6 => divisibility_conditions W 1 2 2 3 4
  | 7 => divisibility_conditions W 1 2 3 3 5
  | 8 => divisibility_conditions W 1 2 3 4 5
  | _ + 9 => divisibility_conditions W 1 2 3 4 6

private theorem valuation_level.valuation_level_succ_implies {W : WeierstrassCurve ℤ_[p]} :
    ∀ {i : ℕ}, valuation_level W (i + 1) → valuation_level W i
  | 0, _ => trivial
  | 1, h => h.1
  | 2, h => ⟨h.1, h.2.1⟩
  | 3, h => ⟨divisibility_conditions.valuation_bound_implies_weierstrass_curve_modular_arithmetic h,
      (pow_dvd_pow _ (by norm_num)).trans (h : divisibility_conditions W 1 1 2 2 3).2.2.2.2,
      divisibility_conditions.valuation_bound_implies_b8_div h⟩
  | 4, h => divisibility_conditions.mono (j₄ := 3) (h_level_rel := 4) h
  | 5, h => divisibility_conditions.mono (j₂ := 2) (j₃ := 2) h
  | 6, h => divisibility_conditions.mono (j₃ := 3) (j₄ := 3) (h_level_rel := 5) h
  | 7, h => divisibility_conditions.mono (j₄ := 4) (h_level_rel := 5) h
  | 8, h => divisibility_conditions.mono (h_level_rel := 6) h
  | _ + 9, h => h

private theorem valuation_level.mono {W : WeierstrassCurve ℤ_[p]} {i j : ℕ} (h : valuation_level W j)
    (hij : i ≤ j) : valuation_level W i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact h
  | succ k ih => exact ih (valuation_level.valuation_level_succ_implies h) (by omega)

private def step_three : kodaira_type → ℕ
  | .kodaira_type_n _ => 0
  | .ctor_kodaira_type => 1
  | .kodaira_type_2 => 2
  | .ctor_variant => 3
  | .kodaira_type_n_2 0 => 4
  | .kodaira_type_n_2 (_ + 1) => 5
  | .kodaira_type_ctor => 6
  | .kodaira_type_intro => 7
  | .kodaira_type_variant => 8

private theorem iterate_monotone_exponent (κ : kodaira_type) : step_three κ ≤ 8 := by
  unfold step_three; split <;> omega

private theorem case_implies_valuation_level {W : WeierstrassCurve ℤ_[p]} :
    ∀ {κ : kodaira_type}, kodaira_type_classification W κ → valuation_level W (step_three κ)
  | .kodaira_type_n _, _ => trivial
  | .ctor_kodaira_type, h => h.1
  | .kodaira_type_2, h => ⟨h.1, h.2.1⟩
  | .ctor_variant, h => ⟨h.1, h.2.1, h.2.2.1⟩
  | .kodaira_type_n_2 0, h => h.1
  | .kodaira_type_n_2 (_ + 1), h => divisibility_conditions.mono (i₃ := 2) (i₄ := 3) (i₆ := 4) h.1.1
  | .kodaira_type_ctor, h => h.1
  | .kodaira_type_intro, h => h.1
  | .kodaira_type_variant, h => h.1

private theorem no_strictly_higher_level_under_transform (hcusp : divisibility_transfer_a6_b8_b6) (h_factorization_3 : divisibility_transfer_type_II_weierstrass_curve_modular_arithmetic_3)
    (h_pullback_prop : divisibility_transfer_type_III) {W W' : WeierstrassCurve ℤ_[p]} (hT : weierstrass_variable_change_equivalence W' W) :
    ∀ {κ : kodaira_type}, kodaira_type_classification W κ → ¬ valuation_level W' (step_three κ + 1)
  | .kodaira_type_n n, h, h' => by
    obtain ⟨hΔ, hc₄⟩ := p_divides_a3_a4_a6_b2.reduction_mod_p_implies_divisibility (W := W') h'
    rw [← hT.equiv_preserves_discriminant] at hΔ
    rw [← hT.weierstrass_equivalence_preserves_c4] at hc₄
    obtain ⟨-, hn, rfl | hn'⟩ := h
    · exact hn (by rwa [zero_add, pow_one])
    · exact hn' hc₄
  | .ctor_kodaira_type, h, h' => h.2 ((hcusp p W' W hT h'.1 h.1).1 h'.2)
  | .kodaira_type_2, h, h' => h.2.2 ((hcusp p W' W hT h'.1 h.1).2.1 h'.2.1 h'.2.2)
  | .ctor_variant, h, h' => by
    obtain ⟨hc, a6_ne_zero_2, coeff_integrality⟩ : valuation_level W' 3 := valuation_level.valuation_level_succ_implies h'
    exact h.2.2.2 ((hcusp p W' W hT hc h.1).2.2 a6_ne_zero_2 coeff_integrality (divisibility_conditions.b6_div_p3_from_j2j3j4j6 h'))
  | .kodaira_type_n_2 0, h, h' => h.2 ((h_factorization_3 p W' W hT).1 (divisibility_conditions.mono h') h.1
      (divisibility_conditions.disc_div_p7_from_j2j3j4j6 h'))
  | .kodaira_type_n_2 (_ + 1), h, h' => h.1.2 ((h_factorization_3 p W' W hT).2 (divisibility_conditions.mono h')
      (divisibility_conditions.mono h.1.1) (h' : divisibility_conditions W' 1 2 2 3 4).2.1)
  | .kodaira_type_ctor, h, h' => h.2 ((h_pullback_prop p W' W hT).1 (divisibility_conditions.mono h') h.1
      (divisibility_conditions.b6_div_p5_from_j2j3j4j6 h'))
  | .kodaira_type_intro, h, h' => h.2 ((h_pullback_prop p W' W hT).2.1 (divisibility_conditions.mono h') h.1
      (h' : divisibility_conditions W' 1 2 3 4 5).2.2.2.1)
  | .kodaira_type_variant, h, h' => h.2 ((h_pullback_prop p W' W hT).2.2 (divisibility_conditions.mono h') h.1
      (h' : divisibility_conditions W' 1 2 3 4 6).2.2.2.2)

private theorem type_n_condition.strictly_decreasing_weierstrass_curve_modular_arithmetic {W : WeierstrassCurve ℤ_[p]} {n m : ℕ} (h : type_n_condition W m)
    (hnm : n < m) : type_n_condition W n ∧ ¬ nondivisibility_condition_n W n := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩ := h
  refine ⟨⟨divisibility_conditions.mono ⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩, ?_⟩
  unfold nondivisibility_condition_n
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    rw [not_not, b₆]
    refine dvd_add ((pow_dvd_pow _ (by omega : 2 * k + 1 + 4 ≤ (m + 4) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega)).trans (h₆.mul_left 4))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h₃ 2
  · rw [not_not]
    refine dvd_sub ((pow_dvd_pow _ (by omega : n + 5 ≤ (m + 5) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega : n + 5 ≤ 1 + (m + 3))).trans ?_)
    · rw [pow_mul]
      exact pow_dvd_pow_of_dvd h₄ 2
    · rw [pow_add]
      exact (mul_dvd_mul h₂ h₆).trans ⟨4, by ring⟩

private theorem transform_preserves_case_level {W W' : WeierstrassCurve ℤ_[p]} (hT : weierstrass_variable_change_equivalence W W') {n m : ℕ}
    (h : kodaira_type_classification W (.kodaira_type_n n)) (h' : kodaira_type_classification W' (.kodaira_type_n m)) : n = m := by
  obtain ⟨hn, hn', -⟩ := h
  obtain ⟨hm, hm', -⟩ := h'
  rw [hT.equiv_preserves_discriminant] at hm hm'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact (hn' ((pow_dvd_pow _ hlt).trans hm)).elim
  · rfl
  · exact (hm' ((pow_dvd_pow _ hlt).trans hn)).elim

private theorem transform_no_strict_increase (h_nonzero_points_sum : invariant_transfer_isomorphic_weierstrass_curve_modular_arithmetic_3) {W W' : WeierstrassCurve ℤ_[p]}
    (hT : weierstrass_variable_change_equivalence W W') {n m : ℕ} (h : kodaira_type_classification W (.kodaira_type_n_2 (n + 1)))
    (h' : kodaira_type_classification W' (.kodaira_type_n_2 (m + 1))) : ¬ n < m := fun hnm =>
  have h'' := type_n_condition.strictly_decreasing_weierstrass_curve_modular_arithmetic h'.1 (n := n + 1) (by omega)
  h''.2 (h_nonzero_points_sum p W W' (n + 1) hT (by omega) h.1 h''.1 h.2)

theorem main_implication_chain_two_proof : main_implication_chain_2_weierstrass_curve_modular_arithmetic := by
  intro hcusp h_factorization_3 h_pullback_prop h_nonzero_points_sum p _ W W' κ hT hW
  have hT' := hT.symm
  refine ⟨fun κ' hW' => ?_, fun h => no_strictly_higher_level_under_transform hcusp h_factorization_3 h_pullback_prop hT' hW
    (valuation_level.mono (j := 9) h (by have := iterate_monotone_exponent κ; omega))⟩
  rcases lt_trichotomy (step_three κ) (step_three κ') with hlt | heq | hlt
  · exact (no_strictly_higher_level_under_transform hcusp h_factorization_3 h_pullback_prop hT' hW
      (valuation_level.mono (case_implies_valuation_level hW') hlt)).elim
  · rcases κ with n | _ | _ | _ | (_ | n) | _ | _ | _ <;>
      rcases κ' with m | _ | _ | _ | (_ | m) | _ | _ | _ <;>
      simp only [step_three] at heq <;> first | rfl | omega | skip
    · rw [transform_preserves_case_level hT hW hW']
    · rw [le_antisymm (not_lt.1 (transform_no_strict_increase h_nonzero_points_sum hT' hW' hW))
        (not_lt.1 (transform_no_strict_increase h_nonzero_points_sum hT hW hW'))]
  · exact (no_strictly_higher_level_under_transform hcusp h_factorization_3 h_pullback_prop hT hW'
      (valuation_level.mono (case_implies_valuation_level hW) hlt)).elim

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
