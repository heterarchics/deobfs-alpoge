module
public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open weierstrass_curve_modular_arithmetic WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma weight_monotone_decrease {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_level_rel : ℕ}
    (hW : divisibility_conditions W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : h_level_rel ≤ i₆) : divisibility_conditions W j₁ j₂ j₃ j₄ h_level_rel :=
  ⟨(pow_dvd_pow _ h₁).trans hW.1, (pow_dvd_pow _ h₂).trans hW.2.1,
    (pow_dvd_pow _ h₃).trans hW.2.2.1, (pow_dvd_pow _ h₄).trans hW.2.2.2.1,
    (pow_dvd_pow _ h₆).trans hW.2.2.2.2⟩

private lemma divisibility_p2_at_1_2_2_3_4 (hD : p_adic_divisibility_lemma) (hW : divisibility_conditions W 1 2 2 3 4)
    {x y : ℤ_[p]} (h : is_reduction_mod_p_point W x y) : (p : ℤ_[p]) ^ 2 ∣ x ∧ (p : ℤ_[p]) ^ 2 ∣ y := by
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [divisibility_conditions, is_reduction_mod_p_point, Affine.equation_iff, pow_one] at hW h
  obtain ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩ := hW
  obtain ⟨he, ⟨x', rfl⟩, -⟩ := h
  have hy : (p : ℤ_[p]) ^ (1 + 1) ∣ y :=
    hD p y (p * b₁ * (p * x') + p ^ 2 * b₃) 1 (Dvd.intro (b₁ * x' + b₃) (by ring))
      (Dvd.intro (x' ^ 3 + p * b₂ * x' ^ 2 + p * b₄ * x' + p * b₆) (by linear_combination -he))
  obtain ⟨Y, rfl⟩ := hy
  have hx : x' ^ 3 = p * (Y ^ 2 + b₁ * x' * Y + b₃ * Y - b₂ * x' ^ 2 - b₄ * x' - b₆) :=
    mul_left_cancel₀ (pow_ne_zero 3 PadicInt.prime_p.ne_zero) (by linear_combination -he)
  obtain ⟨x'', rfl⟩ := PadicInt.prime_p.dvd_of_dvd_pow (Dvd.intro _ hx.symm)
  exact ⟨Dvd.intro x'' (by ring), dvd_mul_right _ _⟩

private lemma divisibility_p2_p3_at_1_2_3_3_5 (hD : p_adic_divisibility_lemma)
    (hW : divisibility_conditions W 1 2 3 3 5) {x y : ℤ_[p]} (h : is_reduction_mod_p_point W x y) :
    (p : ℤ_[p]) ^ 2 ∣ x ∧ (p : ℤ_[p]) ^ 3 ∣ y := by
  obtain ⟨⟨X, rfl⟩, -⟩ :=
    divisibility_p2_at_1_2_2_3_4 hD (weight_monotone_decrease hW le_rfl le_rfl (by norm_num)
      le_rfl (by norm_num)) h
  refine ⟨dvd_mul_right _ _, ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [divisibility_conditions, is_reduction_mod_p_point, Affine.equation_iff, pow_one] at hW h
  obtain ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩ := hW
  exact hD p y (p * b₁ * (p ^ 2 * X) + p ^ 3 * b₃) 2 (Dvd.intro (b₁ * X + b₃) (by ring))
    (Dvd.intro (p * X ^ 3 + p * b₂ * X ^ 2 + b₄ * X + b₆) (by linear_combination -h.1))

private lemma univ_from_valuation_height_bounds_5_2 (hD : p_adic_divisibility_lemma)
    (hW : kodaira_type_classification W .kodaira_type_ctor) : uniform_x_divisibility_condition W Set.univ := by
  refine ⟨2, fun x y h _ => ⟨(divisibility_p2_at_1_2_2_3_4 hD hW.1 h).1, fun ⟨Z, morphism_evaluation_at_points⟩ => hW.2 ?_⟩⟩
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := divisibility_p2_at_1_2_2_3_4 hD hW.1 h
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [kodaira_type_classification, divisibility_conditions, is_reduction_mod_p_point, Affine.equation_iff, pow_one] at hW h morphism_evaluation_at_points
  obtain ⟨⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩, -⟩ := hW
  refine Dvd.intro (p * Z ^ 2 - 4 * p * X ^ 3 - p * b₁ ^ 2 * X ^ 2 - 4 * p * b₂ * X ^ 2 -
    2 * b₁ * b₃ * X - 4 * b₄ * X) ?_
  simp only [WeierstrassCurve.b₆]
  linear_combination 4 * h.1 -
    (2 * (p ^ 2 * Y) + p * b₁ * (p ^ 2 * X) + p ^ 2 * b₃ + p ^ (2 + 1) * Z) * morphism_evaluation_at_points

private lemma univ_from_valuation_height_bounds_5_3 (hD : p_adic_divisibility_lemma)
    (hW : kodaira_type_classification W .kodaira_type_intro) : pair_sum_divisibility_condition W Set.univ := by
  intro x₁ y₁ x₂ y₂ h₁ h₂ _ _
  obtain ⟨⟨X₁, rfl⟩, ⟨Y₁, rfl⟩⟩ := divisibility_p2_p3_at_1_2_3_3_5 hD hW.1 h₁
  obtain ⟨⟨X₂, rfl⟩, ⟨Y₂, rfl⟩⟩ := divisibility_p2_p3_at_1_2_3_3_5 hD hW.1 h₂
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [kodaira_type_classification, divisibility_conditions, pow_one] at hW ⊢
  obtain ⟨⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, -⟩, ha⟩ := hW
  refine ⟨3, Dvd.intro (Y₁ + Y₂ + b₁ * X₁ + b₃) (by ring), fun ⟨Z, morphism_evaluation_at_points⟩ => ha ?_⟩
  exact Dvd.intro (Z - X₁ ^ 2 - X₁ * X₂ - X₂ ^ 2 - b₂ * (X₁ + X₂) + b₁ * Y₂)
    (by linear_combination -morphism_evaluation_at_points)

private lemma not_from (hD : p_adic_divisibility_lemma)
    (hW : kodaira_type_classification W .kodaira_type_variant) {x y : ℤ_[p]} : ¬ is_reduction_mod_p_point W x y := by
  intro h
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := divisibility_p2_p3_at_1_2_3_3_5 hD
    (weight_monotone_decrease hW.1 le_rfl le_rfl le_rfl (by norm_num) le_rfl) h
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [kodaira_type_classification, divisibility_conditions, is_reduction_mod_p_point, Affine.equation_iff, pow_one] at hW h
  obtain ⟨⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩, ha⟩ := hW
  exact ha (Dvd.intro (Y ^ 2 + b₁ * X * Y + b₃ * Y - X ^ 3 - b₂ * X ^ 2 - b₄ * X)
    (by linear_combination h.1))

theorem main_theorem_implies_reduction_conductor_reverse : implies_reduction_conductor_rev := by
  intro hD p _ W
  refine ⟨fun h => ⟨[], [Set.univ], by simp, ?_, fun _ _ _ => Or.inr ⟨Set.univ, by simp⟩, by simp⟩,
    fun h => ⟨[Set.univ], [], ?_, by simp, fun _ _ _ => Or.inl ⟨Set.univ, by simp⟩, by simp⟩,
    fun h => ⟨[], [], by simp, by simp, fun _ _ hc => (not_from hD h hc).elim,
      by simp⟩⟩
  · simpa using univ_from_valuation_height_bounds_5_2 hD h
  · simpa using univ_from_valuation_height_bounds_5_3 hD h

end valuation_height_bounds_4
