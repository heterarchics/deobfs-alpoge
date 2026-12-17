module
public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]} {k : ℕ}

private lemma p_adic_divisibility_y (hD : p_adic_divisibility_lemma)
    (hW : divisibility_conditions W 1 1 (k + 3) (k + 3) (2 * k + 5)) {x y : ℤ_[p]}
    (hP : is_reduction_mod_p_point W x y) (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) : (p : ℤ_[p]) ^ (k + 3) ∣ y := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ := hW
  obtain ⟨u, rfl⟩ := hx
  have hE := (W.toAffine.equation_iff _ y).1 hP.1
  refine hD p y (W.a₁ * ((p : ℤ_[p]) ^ (k + 2) * u) + W.a₃) (k + 2)
    ⟨a * u + c, by linear_combination ((p : ℤ_[p]) ^ (k + 2) * u) * ha + hc⟩
    ⟨(p : ℤ_[p]) ^ (k + 1) * u ^ 3 + b * u ^ 2 + d * u + e, ?_⟩
  linear_combination hE + ((p : ℤ_[p]) ^ (k + 2) * u) ^ 2 * hb +
    ((p : ℤ_[p]) ^ (k + 2) * u) * hd + he

private lemma p_adic_quadratic_divisibility (hD : p_adic_divisibility_lemma)
    (hW : divisibility_conditions W 1 1 (k + 3) (k + 3) (2 * k + 5)) {x y : ℤ_[p]}
    (hP : is_reduction_mod_p_point W x y) (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) :
    (p : ℤ_[p]) ^ (2 * k + 6) ∣ W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  obtain ⟨v, rfl⟩ := p_adic_divisibility_y hD hW hP hx
  have hE := (W.toAffine.equation_iff x _).1 hP.1
  obtain ⟨⟨a, ha⟩, -, ⟨c, hc⟩, -, -⟩ := hW
  obtain ⟨u, rfl⟩ := hx
  refine ⟨v * (v + a * u + c) - (p : ℤ_[p]) ^ k * u ^ 3, ?_⟩
  linear_combination -hE + ((p : ℤ_[p]) ^ (k + 2) * u) * ((p : ℤ_[p]) ^ (k + 3) * v) * ha +
    ((p : ℤ_[p]) ^ (k + 3) * v) * hc

private lemma p_adic_derivative_nondivisibility (h₂ : (p : ℤ_[p]) ^ 1 ∣ W.a₂)
    (h_subsolution : ¬ (p : ℤ_[p]) ^ (2 * k + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) {x : ℤ_[p]}
    (hx : (p : ℤ_[p]) ^ (2 * k + 6) ∣ W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    ¬ (p : ℤ_[p]) ^ (k + 4) ∣ 2 * W.a₂ * x + W.a₄ := by
  rintro ⟨w, hw⟩
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨g, hg⟩ := hx
  refine h_subsolution ⟨(p : ℤ_[p]) * w ^ 2 - 4 * b * g, ?_⟩
  linear_combination (2 * W.a₂ * x + W.a₄ + (p : ℤ_[p]) ^ (k + 4) * w) * hw - 4 * W.a₂ * hg -
    4 * (p : ℤ_[p]) ^ (2 * k + 6) * g * hb

private lemma divisibility_of_set_elements (hD : p_adic_divisibility_lemma)
    (hW : divisibility_conditions W 1 1 (k + 3) (k + 3) (2 * k + 5))
    (h_subsolution : ¬ (p : ℤ_[p]) ^ (2 * k + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) {A : Set ℤ_[p]}
    (hA : ∀ x ∈ A, (p : ℤ_[p]) ^ (k + 2) ∣ x)
    (hdiff : ∀ x₁ ∈ A, ∀ x₂ ∈ A, (p : ℤ_[p]) ^ (k + 4) ∣ W.a₂ * (x₁ - x₂)) :
    pair_sum_divisibility_condition W A := by
  intro x₁ y₁ x₂ y₂ hP₁ hP₂ hx₁ hx₂
  have hy₁ := p_adic_divisibility_y hD hW hP₁ (hA x₁ hx₁)
  have hy₂ := p_adic_divisibility_y hD hW hP₂ (hA x₂ hx₂)
  have hN := p_adic_derivative_nondivisibility hW.2.1 h_subsolution
    (p_adic_quadratic_divisibility hD hW hP₁ (hA x₁ hx₁))
  obtain ⟨⟨a, ha⟩, -, ⟨c, hc⟩, -, -⟩ := hW
  obtain ⟨u₁, rfl⟩ := hA x₁ hx₁
  obtain ⟨sum_problem_instance_parameters, rfl⟩ := hA x₂ hx₂
  obtain ⟨v₁, rfl⟩ := hy₁
  obtain ⟨v₂, rfl⟩ := hy₂
  refine ⟨k + 3, ⟨v₁ + v₂ + a * u₁ + c, ?_⟩, fun ⟨w, hw⟩ ↦ hN ?_⟩
  · linear_combination ((p : ℤ_[p]) ^ (k + 2) * u₁) * ha + hc
  · obtain ⟨z, hz⟩ := hdiff _ hx₁ _ hx₂
    refine ⟨w - (p : ℤ_[p]) ^ k * (u₁ ^ 2 + u₁ * sum_problem_instance_parameters + sum_problem_instance_parameters ^ 2) + z + a * v₂, ?_⟩
    linear_combination hw + hz + ((p : ℤ_[p]) ^ (k + 3) * v₂) * ha

private lemma root_difference_divisibility (hD : p_adic_divisibility_lemma)
    (hW : divisibility_conditions W 1 1 (k + 3) (k + 3) (2 * k + 5)) {x y x₀ y₀ : ℤ_[p]}
    (hP : is_reduction_mod_p_point W x y) (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) (hP₀ : is_reduction_mod_p_point W x₀ y₀)
    (hx₀ : (p : ℤ_[p]) ^ (k + 2) ∣ x₀) :
    (p : ℤ_[p]) ^ (k + 3) ∣ x - x₀ ∨ (p : ℤ_[p]) ^ (k + 4) ∣ W.a₂ * (x + x₀) + W.a₄ := by
  obtain ⟨g, hg⟩ := p_adic_quadratic_divisibility hD hW hP hx
  obtain ⟨g₀, hg₀⟩ := p_adic_quadratic_divisibility hD hW hP₀ hx₀
  obtain ⟨t, ht⟩ := dvd_sub hx hx₀
  have hq : (p : ℤ_[p]) ^ (k + 2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have height_one_spectrum_of_maximal : (p : ℤ_[p]) ^ (k + 4) ∣ t * (W.a₂ * (x + x₀) + W.a₄) := by
    refine ⟨g - g₀, mul_left_cancel₀ hq ?_⟩
    linear_combination -(W.a₂ * (x + x₀) + W.a₄) * ht + hg - hg₀
  by_cases existence_special_eigenvector : (p : ℤ_[p]) ∣ t
  · left
    rw [ht, pow_succ]
    exact mul_dvd_mul_left _ existence_special_eigenvector
  · exact Or.inr (PadicInt.prime_p.pow_dvd_of_dvd_mul_left _ existence_special_eigenvector height_one_spectrum_of_maximal)

theorem main_result_even_conductor : chain_to_even_conductor_3 := by
  intro hD hS h_domain p _ W n hn hn₁ hT
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by obtain ⟨j, rfl⟩ := hn; omega⟩
  obtain ⟨hst, h_subsolution⟩ : type_n_condition W (2 * k + 2) ∧ nondivisibility_condition_n W (2 * k + 2) := hT
  have homogeneous_form_eval_diophantine_approximation_main_2 : ¬ Odd (2 * k + 2) := Nat.not_odd_iff_even.2 ⟨k + 1, by ring⟩
  simp only [nondivisibility_condition_n, homogeneous_form_eval_diophantine_approximation_main_2, ↓reduceIte] at h_subsolution
  replace h_subsolution : ¬ (p : ℤ_[p]) ^ (2 * k + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := h_subsolution
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hst.1
  have hW : divisibility_conditions W 1 1 (k + 3) (k + 3) (2 * k + 5) :=
    ⟨h₁, h₂, by convert h₃ using 2; omega, by convert h₄ using 2; omega, h₆⟩
  have h_key (x y : ℤ_[p]) (hP : is_reduction_mod_p_point W x y) :
      (p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ (k + 2) ∣ x := by
    have := (hS p W (2 * k + 2) (by omega) hst x y hP).2
    convert this using 3
    omega
  have depth_bound_hypothesis := h_domain p W (2 * k + 2) (by omega) hst
  by_cases hex : ∃ x₀ y₀, is_reduction_mod_p_point W x₀ y₀ ∧ (p : ℤ_[p]) ^ (k + 2) ∣ x₀
  · obtain ⟨x₀, y₀, hP₀, hx₀⟩ := hex
    refine ⟨[{x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂},
      {x | (p : ℤ_[p]) ^ (k + 2) ∣ x ∧ (p : ℤ_[p]) ^ (k + 3) ∣ x - x₀},
      {x | (p : ℤ_[p]) ^ (k + 2) ∣ x ∧ (p : ℤ_[p]) ^ (k + 4) ∣ W.a₂ * (x + x₀) + W.a₄}], [],
      ?_, by simp, ?_, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro A (rfl | rfl | rfl)
      · exact depth_bound_hypothesis
      · refine divisibility_of_set_elements hD hW h_subsolution (fun x hx ↦ hx.1) fun x₁ hx₁ x₂ hx₂ ↦ ?_
        rw [pow_succ, mul_comm W.a₂, ← sub_sub_sub_cancel_right x₁ x₂ x₀]
        exact mul_dvd_mul (dvd_sub hx₁.2 hx₂.2) (pow_one (p : ℤ_[p]) ▸ h₂)
      · refine divisibility_of_set_elements hD hW h_subsolution (fun x hx ↦ hx.1) fun x₁ hx₁ x₂ hx₂ ↦ ?_
        convert dvd_sub hx₁.2 hx₂.2 using 1
        ring
    · intro x y hP
      refine Or.inl ?_
      rcases h_key x y hP with h | h
      · exact ⟨_, List.mem_cons_self .., h⟩
      · rcases root_difference_divisibility hD hW hP h hP₀ hx₀ with h' | h'
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h, h'⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h, h'⟩
  · refine ⟨[{x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}], [], by simpa using depth_bound_hypothesis, by simp, ?_, by simp⟩
    intro x y hP
    refine Or.inl ⟨_, List.mem_cons_self .., ?_⟩
    exact (h_key x y hP).resolve_right fun h ↦ hex ⟨x, y, hP, h⟩

end valuation_height_bounds_4
