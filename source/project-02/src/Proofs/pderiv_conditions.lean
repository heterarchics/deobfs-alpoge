module
public import Proofs.power_series_divisibility
public import Proofs.pderiv_aeval_chain_rule

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence.power_series_vanishing_and_divisibility
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {ι T F : Type} [Fintype ι] [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {arithmetic_expression_p_a_N : T → ι → MvPolynomial ι ℤ}

omit [Fintype ι] in
theorem pderiv_satisfies_base {weighted_j_derivative : ℕ} (hD : ∀ t l, bounded_height_number_field_structure weighted_j_derivative (arithmetic_expression_p_a_N t l))
    (h_denominator_bound : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (arithmetic_expression_p_a_N t l)) (t : T) (l : ι) :
    field_extension_data w J 1 weighted_j_derivative (MvPowerSeries.pderiv t (w l)) :=
  ⟨arithmetic_expression_p_a_N t l, hD t l, by rw [pow_one, mul_comm]; exact h_denominator_bound t l⟩

theorem field_extension_data.bounded_pderiv {m N b j_invariant_shifted_product weighted_j_derivative : ℕ} (hcard : Fintype.card ι ≤ m) (left_kernel_of_one_minus_eps : bounded_height_number_field_structure j_invariant_shifted_product J)
    (hD : ∀ t l, bounded_height_number_field_structure weighted_j_derivative (arithmetic_expression_p_a_N t l))
    (h_denominator_bound : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (arithmetic_expression_p_a_N t l))
    {f : MvPowerSeries T F} (h : field_extension_data w J N b f) (t : T) :
    field_extension_data w J (N + 2) (N + 2 * b + 2 * j_invariant_shifted_product + weighted_j_derivative + m + 1) (MvPowerSeries.pderiv t f) := by
  obtain ⟨A, hA, hfA⟩ := h
  set D := MvPowerSeries.pderiv (R := F) t
  set j := aeval w J
  have hchain : ∀ P : MvPolynomial ι ℤ,
      j * D (aeval w P) = aeval w (∑ l, MvPolynomial.pderiv l P * arithmetic_expression_p_a_N t l) := by
    intro P
    rw [schmidt_bunnell_jacobian.pderiv_aeval_chain_rule_schmidt_bunnell_jacobian, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← h_denominator_bound t l]
    ring
  have house_pow_le_pow_house : ((N : MvPowerSeries T F) * j ^ (N - 1)) * j = N * j ^ N := by
    rcases N with _ | N
    · simp
    · simp [pow_succ, mul_assoc]
  have hquot : D f * j ^ (N + 2) = j * (j * D (aeval w A)) - N * aeval w A * (j * D j) := by
    have hD := congrArg D hfA
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul] at hD
    rw [← hD, ← hfA]
    linear_combination (-(f * j * D j)) * house_pow_le_pow_house
  refine ⟨J * ∑ l, MvPolynomial.pderiv l A * arithmetic_expression_p_a_N t l -
    C (N : ℤ) * A * ∑ l, MvPolynomial.pderiv l J * arithmetic_expression_p_a_N t l, ?_, ?_⟩
  · have hsum : ∀ {g : ℕ} (P : MvPolynomial ι ℤ), bounded_height_number_field_structure g P →
        bounded_height_number_field_structure (2 * g + weighted_j_derivative + m) (∑ l, MvPolynomial.pderiv l P * arithmetic_expression_p_a_N t l) := fun P hP =>
      bounded_height_number_field_structure.mono (by rw [Finset.card_univ]; omega)
        (bounded_height_number_field_structure.growth_bound_finset_sum Finset.univ _ fun l _ =>
          bounded_height_number_field_structure.mul (bounded_height_number_field_structure.bounded_pderiv l hP) (hD t l))
    have hN : bounded_height_number_field_structure N (C (N : ℤ) : MvPolynomial ι ℤ) :=
      height_constant_number_field_approximation_and_witt_vectors _ (by simpa using Nat.lt_two_pow_self.le)
    exact bounded_height_number_field_structure.sub_2
      (bounded_height_number_field_structure.mono (by omega) (bounded_height_number_field_structure.mul left_kernel_of_one_minus_eps (hsum A hA)))
      (bounded_height_number_field_structure.mono (by omega)
        (bounded_height_number_field_structure.mul (bounded_height_number_field_structure.mul hN hA) (hsum J left_kernel_of_one_minus_eps)))
  · rw [hquot, map_sub, map_mul, map_mul, map_mul, ← hchain, ← hchain, aeval_C]
    simp [j]

end valuation_height_bounds_3.derivations_and_power_series_independence.power_series_vanishing_and_divisibility
