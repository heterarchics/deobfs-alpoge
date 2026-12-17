module
public import Proofs.p_adic_lattice_points

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

open diophantine_approximation_height_bounds MvPolynomial

variable {p : ℕ}

private lemma combined_index_map_vanishes_at_origin (Λ : PeriodPair) : lattice_point_from_zmod_pair Λ (0 : Fin 2 → ZMod 2) = 0 := by
  simp [lattice_point_from_zmod_pair]

private lemma aeval_rename_weierstrass_evaluation (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p)
    (P : MvPolynomial (Fin 3) ℤ) :
    aeval (period_pair_eval Λ) (rename (triple_index_map h a) P) =
      aeval ![Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a), Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a),
        Λ.g₂ / 2] P := by
  have boolean_component_weight : period_pair_eval Λ ∘ triple_index_map h a = ![Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a),
      Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a), Λ.g₂ / 2] := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_rename, boolean_component_weight]

private lemma aeval_sum_weierstrass_polynomial_identity [NeZero p] (Λ : PeriodPair) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aeval (period_pair_eval Λ) (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none) :
        MvPolynomial (p_adic_index_type p) ℤ) =
      ∑ i, (b i : ℂ) * sum_weierstrass_p_squared Λ (S i m) := by
  simp [sum_weierstrass_p_squared, period_pair_eval, sum_of_two_lattice_shifts, combined_index_map_vanishes_at_origin]

theorem main_result_3 : main_implication_2_polynomial_coefficient_valuation_bounds := by
  intro h_smooth_coprime computable_expression p _ Λ Q N S b a k hp hQ
  rw [computable_expression p Λ _ _ k hp, composed_polynomial, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_sum_weierstrass_polynomial_identity, map_sum]
  congr 1
  · simp [Finset.sum_apply]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, aeval_rename_weierstrass_evaluation, aeval_rename_weierstrass_evaluation,
      ← hQ _ _ (h_smooth_coprime p Λ (m 0) hp).1, ← hQ _ _ (h_smooth_coprime p Λ (m 1) hp).2]
    simp [mul_assoc]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
