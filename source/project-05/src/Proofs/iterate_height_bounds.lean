module

public import Proofs.orbit_prime_divisors

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open MvPolynomial rigid_pair diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

variable {F : Type} [Field F] [NumberField F]

private theorem base_case_height_bound_algebraic_height_bounds_2 (g : ℕ) (e : Fin 2) :
    mv_poly_height_bounded_by (g + 1) (X e : MvPolynomial (Fin 2) F) := by
  refine ⟨by rw [totalDegree_X]; omega, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp only [height_one_height_bound_algebraic_independence, height_zero_height_bound_algebraic_independence] <;> positivity

private theorem iterate_height_bound_algebraic_height_bounds_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hC : height_bounded_polynomial_substitution G) {g d : ℕ}
    {f : rigid_pair F d} (hf : bounded_form_condition g f) (j : ℕ) (e : Fin 2) :
    mv_poly_height_bounded_by (G^[j] (g + 1)) (f.iterated_polynomial_substitution_resultant_iteration j e) := by
  induction j generalizing e with
  | zero => exact base_case_height_bound_algebraic_height_bounds_2 g e
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hC _ F _ _ ((hf.2 e).mono ((Nat.le_succ g).trans (hG.le_iterate_self j _))) ih

private theorem subtraction_height_bound {s g : ℕ} {A B : MvPolynomial (Fin 2) F} {β : F}
    (hA : mv_poly_height_bounded_by s A) (hB : mv_poly_height_bounded_by s B) (hβ : ht β ≤ g) :
    mv_poly_height_bounded_by (2 * s + g + 1) (A - C β * B) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (hA.1.trans (by omega)) ?_), fun m => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hB.1.trans (by omega)
  · rw [coeff_sub, coeff_C_mul]
    have h₁ := ht_sub_le (A.coeff m) (β * B.coeff m)
    have h₂ := height_mul_le_add_height_bound_algebraic_independence β (B.coeff m)
    have h₃ := hA.2 m
    have h₄ := hB.2 m
    have h₅ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    push_cast
    linarith

theorem lift_preserves_height_bound_algebraic_height_bounds_2_2 : lift_preserves_height_bound_algebraic_height_bounds_2_5 := by
  intro G G' left_kernel_of_one_minus_eps hD hC g F _ _ d f β i hf hβ hi
  have hG := left_kernel_of_one_minus_eps.1
  have h_level_relation : G^[99] (G^[i] (g + 1)) ≤ G' g := by
    refine (hG.iterate_bound_to_lift (x := fun j => G^[j] (g + 1)) ?_ ?_ fun j _ => ?_).trans (left_kernel_of_one_minus_eps.2 g)
    · exact hi.trans (hG.le_iterate_self 97 g)
    · have := hG.iterate_growth_bound_growing_function_iteration_bounds 99 g
      simp only [Function.iterate_zero_apply]
      omega
    · simp only [Function.iterate_succ_apply']
      exact hG.lift_iterate_monotone (i := 1) (j := 99) (by norm_num) le_rfl
  have hsize : 2 * G^[i] (g + 1) + g + 1 ≤ G' g := by
    have h₁ : G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[1] (G^[i] (g + 1)) :=
      hG.c_plus_8_le_C (i := 0) le_rfl le_rfl
    have h₂ : G^[i] (g + 1) + G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[2] (G^[i] (g + 1)) :=
      hG.c_plus_8_le_C h₁ (hG.le_iterate_self 1 _)
    have h₃ := hG.le_iterate_self i (g + 1)
    have h₄ := hG.lift_iterate_monotone (i := 2) (j := 99) (b := G^[i] (g + 1)) (by norm_num) le_rfl
    omega
  have hA := iterate_height_bound_algebraic_height_bounds_2 hG hC hf i
  refine ⟨(hD _ _ F _ (f.iterate_scaled_is_homogeneous β i)
    (subtraction_height_bound (hA 0) (hA 1) hβ)).mono hsize,
    (hD _ _ F _ (iterate_homogeneous_degree_valuation_height_bounds_5 f i 1) (hA 1)).mono ?_⟩
  have := hG.le_iterate_self 99 (G^[i] (g + 1))
  omega

end valuation_height_bounds_4.algebraic_height_bounds
