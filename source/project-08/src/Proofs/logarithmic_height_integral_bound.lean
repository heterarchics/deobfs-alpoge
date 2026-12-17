module
public import Proofs.integral_poly_system
import Proofs.thue_product_formula
import Proofs.padic_frobenius_twist
import Proofs.product_formula_heights_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

private lemma eval_four_points (x y : ℤ) (i : Fin 4) :
    def_homogeneous_component_map x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) := by
  fin_cases i <;> simp [def_homogeneous_component_map]

private lemma inverse_matrix_formula (n : ℕ) (φ : ℤ[X]) (x y : ℤ)
    (phi_x_none_eq : ((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0) (i : Fin 4) :
    cauchy_determinant (def_homogeneous_component_map x y) (def_matrix_entry_from_eval n φ x y)
        (fun _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      1 / ((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) *
        ![((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((homogeneous_form_eval_integral_point_heights (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((homogeneous_form_eval_integral_point_heights (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] i := by
  fin_cases i <;> simp [cauchy_determinant, Matrix.det_unique, def_homogeneous_component_map, def_matrix_entry_from_eval] at phi_x_none_eq ⊢ <;> field_simp

theorem logarithmic_height_bound_integral_point_heights {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y R : ℤ} {B E : ℝ} (hm : m ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (heq : homogeneous_form_eval_integral_point_heights n φ x y = m)
    (phi_x_none_eq : homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y ≠ 0) (hR : R ≠ 0)
    (log_height_division_bound : ∀ q : ℤ, q ∣ homogeneous_form_eval_integral_point_heights (n - 1) (derivative φ) x y → q ∣ homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y → q ∣ R)
    (log_height_eq_2 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |((homogeneous_form_eval_integral_point_heights (n - 1) (derivative φ) x y : ℤ) : ℝ)|
      |((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℝ)|)
    (h_j_bound_2 : height_bound_condition_implicit_height_bound_framework (integral_assignment n φ m) (def_homogeneous_component_map x y) (def_matrix_entry_from_eval n φ x y) E) :
    ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤ E := by
  classical
  have h_congruence : x * homogeneous_form_eval_integral_point_heights (n - 1) (derivative φ) x y + y * homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y =
      (n : ℤ) * m := by
    rw [homogeneous_recurrence hn, heq]
  obtain ⟨a, b, ha, hb, hunit, hle⟩ := product_formula_main_bound hn hx hy hR h_congruence log_height_division_bound log_height_eq_2
  have h_coeff_ne_zero : ((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast phi_x_none_eq
  have hc : 1 / ((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := one_div_ne_zero h_coeff_ne_zero
  have left_kernel_of_one_minus_eps := h_j_bound_2 (fun v _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (a v))
    (fun w _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))
    (fun v => by rw [inverse_matrix_formula n φ x y h_coeff_ne_zero]; exact mul_ne_zero hc (ha v))
    (fun w => by rw [inverse_matrix_formula n φ x y h_coeff_ne_zero]; exact mul_ne_zero hc (hb w))
  have hfin : ∀ w : FinitePlace ℚ, ¬ ((∀ j, integral_assignment n φ m j ≠ 0 → w (integral_assignment n φ m j) = 1) ∧
      ∃ _ : Unit, w (def_homogeneous_component_map x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))) ≠ 1) := by
    rintro w ⟨cubic_diophantine_bound_for_helper_fn, -, hs⟩
    apply hs
    rw [eval_four_points]
    refine hunit w ?_
    have hm1 : w (m : ℚ) = 1 := by simpa [integral_assignment] using cubic_diophantine_bound_for_helper_fn (.inr 0) (by simpa [integral_assignment] using hm)
    have hn1 : w (n : ℚ) = 1 := by
      simpa [integral_assignment] using cubic_diophantine_bound_for_helper_fn (.inr 1) (by simp [integral_assignment]; omega)
    push_cast
    rw [map_mul, hn1, hm1, one_mul]
  simp only [hfin, inverse_matrix_formula n φ x y h_coeff_ne_zero, ite_false, sub_zero] at left_kernel_of_one_minus_eps
  have hrange : (Set.range fun w : FinitePlace ℚ => ![((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((homogeneous_form_eval_integral_point_heights (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((homogeneous_form_eval_integral_point_heights (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] (b w)).Finite :=
    (Set.finite_range _).subset (by rintro _ ⟨w, rfl⟩; exact ⟨b w, rfl⟩)
  have hsum := product_formula_scaling_invariance hc _ _ ha hb hrange
  rw [normalized_log_sum_heights_valuations_kahler, Module.finrank_self, Nat.cast_one, div_one] at hsum
  linarith

end valuation_height_bounds_4.Integral
