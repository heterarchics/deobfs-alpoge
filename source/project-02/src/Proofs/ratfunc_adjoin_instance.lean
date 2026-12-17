import Proofs.valuation_bound_implication_chain

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.schneider_transcendence_height

namespace bounded_height_framework.valuation_bound_main_theorem.valuation_subring_approximation_3

scoped instance (priority := high) h_base_case : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

def x_pow_6_minus_1 : RatFunc ℚ := RatFunc.X ^ 6 - 1

theorem x_pow_6_minus_1_ne_zero : x_pow_6_minus_1 ≠ 0 := by
  intro h
  apply RatFunc.transcendental_X (K := ℚ)
  refine ⟨Polynomial.X ^ 6 - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1, ?_⟩
  simpa [x_pow_6_minus_1] using h

def line_chart : auxiliary_polynomial_system_height_bound_transcendence ℚ (RatFunc ℚ) where
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  adjoin_eq_top_4 := by
    exact top_unique ((RatFunc.adjoin_X (K := ℚ)).symm.le.trans
      (IntermediateField.adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨1, rfl⟩))))

def x1_pow6_minus_x0_pow6 : MvPolynomial (Fin 2) ℚ := X 1 ^ 6 - X 0 ^ 6

theorem aeval_maps_to_x_pow6_minus_1 : aeval line_chart.x x1_pow6_minus_x0_pow6 = x_pow_6_minus_1 := by
  show aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X 1 ^ 6 - X 0 ^ 6) = RatFunc.X ^ 6 - 1
  simp

def test_equation : delta_structure line_chart where
  count := 1
  size := 1
  eqn _ _ := x1_pow6_minus_x0_pow6
  deg _ := 6
  level := 2
  weight _ := 1
  system_positive_at_index := two_pos
  homogeneous _ _ := (isHomogeneous_X_pow 1 6).sub (isHomogeneous_X_pow 0 6)
  proper _ := ⟨0, by rw [aeval_maps_to_x_pow6_minus_1]; exact x_pow_6_minus_1_ne_zero⟩

def lift_to_extended_index : Fin 1 → RatFunc ℚ := fun _ => RatFunc.X

def coeff (i : Fin 2) : RatFunc ℚ := RatFunc.X ^ (i : ℕ) / x_pow_6_minus_1

end bounded_height_framework.valuation_bound_main_theorem.valuation_subring_approximation_3
