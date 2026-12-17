module
public import Proofs.algebraic_height_bounds_lift

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

private theorem rational_solution_of_linear_system {x y : ℝ} {a b c d e f : ℚ} (det_bound_divisibility : a * d - b * c ≠ 0)
    (h₁ : (a : ℝ) * x + b * y = e) (h₂ : (c : ℝ) * x + d * y = f) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  have hdet' : (a : ℝ) * d - b * c ≠ 0 := by exact_mod_cast det_bound_divisibility
  refine ⟨(e * d - b * f) / (a * d - b * c), (a * f - c * e) / (a * d - b * c), ?_, ?_⟩
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination d * h₁ - b * h₂
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination a * h₂ - c * h₁

private theorem rational_point_from_rational_squared_distances {P : Fin 4 → ℚ × ℚ} {i j k : Fin 4}
    (hc : ((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0)
    {x y : ℝ} (h : ∀ l, ∃ t : ℚ, (x - (P l).1) ^ 2 + (y - (P l).2) ^ 2 = (t : ℝ) ^ 2) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  obtain ⟨sc_inv_lam_pow_c, hi⟩ := h i
  obtain ⟨coordinate_growth_bound, hj⟩ := h j
  obtain ⟨joint_vanishing_ideal, hk⟩ := h k
  refine rational_solution_of_linear_system (a := 2 * ((P j).1 - (P i).1)) (b := 2 * ((P j).2 - (P i).2))
    (c := 2 * ((P k).1 - (P i).1)) (d := 2 * ((P k).2 - (P i).2))
    (e := sc_inv_lam_pow_c ^ 2 - coordinate_growth_bound ^ 2 + (P j).1 ^ 2 + (P j).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (f := sc_inv_lam_pow_c ^ 2 - joint_vanishing_ideal ^ 2 + (P k).1 ^ 2 + (P k).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (by contrapose! hc; linear_combination hc / 4) ?_ ?_
  · push_cast
    linear_combination hi - hj
  · push_cast
    linear_combination hi - hk

private theorem lift_rational_pair_to_real {e : ℕ} {x y : ℚ} (h : bounded_algebraic_dependence e ![x, y]) :
    bounded_algebraic_dependence e ![(x : ℝ), (y : ℝ)] := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have boolean_component_weight : ![(x : ℝ), (y : ℝ)] = algebraMap ℚ ℝ ∘ ![x, y] := by
    ext i; fin_cases i <;> simp
  rw [boolean_component_weight, MvPolynomial.aeval_algebraMap_apply, hz, map_zero]

private def unit_square_corners : Fin 4 → ℚ × ℚ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem main_property_implies_conclusions_2 : main_property_implies_conclusions := by
  intro B hB
  have hR : real_distance_rational_property_four_points B := by
    intro g P hP ⟨i, j, k, hc⟩ hg x y h
    obtain ⟨x₀, y₀, rfl, rfl⟩ := rational_point_from_rational_squared_distances hc h
    refine lift_rational_pair_to_real (hB g P hP hg x₀ y₀ fun l ↦ ?_)
    obtain ⟨t, ht⟩ := h l
    exact ⟨t, by exact_mod_cast ht⟩
  refine ⟨hR, fun x y h₀ h₁ h₂ h₃ ↦ hR 1 unit_square_corners ?_ ⟨0, 1, 2, by simp [unit_square_corners]⟩
    ?_ x y fun i ↦ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [unit_square_corners]
  · intro i
    fin_cases i <;> simp [unit_square_corners, prop_rational_bounded_by_g]
  · fin_cases i <;> simpa [unit_square_corners]

end valuation_height_bounds_4.algebraic_height_bounds
