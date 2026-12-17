module
public import Proofs.recurrence_cost_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.norm_boundedness_and_linear_algebra
open MvPolynomial bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 bounded_height_framework_2.V.height_bound_roth_theorem.recurrence_cost_and_monotonicity
open Fintype (card)

theorem mv_polynomial_l1_norm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (P + Q) ≤ mv_polynomial_coefficient_sum_abs P + mv_polynomial_coefficient_sum_abs Q := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

theorem variable_is_weight_one {σ : Type} (i : σ) : mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

theorem mv_polynomial_l1_norm_neg {σ : Type} (P : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (-P) = mv_polynomial_coefficient_sum_abs P := by
  unfold mv_polynomial_coefficient_sum_abs
  rw [MvPolynomial.support_neg]
  simp only [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem weight_X_mul_X_eq_one {σ : Type} (i j : σ) : mv_polynomial_coefficient_sum_abs (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

theorem weight_sum_X_le_card {ι : Type} [Fintype ι] : mv_polynomial_coefficient_sum_abs (∑ i, X i : MvPolynomial ι ℤ) ≤ card ι := by
  classical
  have key : ∀ s : Finset ι, mv_polynomial_coefficient_sum_abs (∑ i ∈ s, X i : MvPolynomial ι ℤ) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mv_polynomial_coefficient_sum_abs]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have := mv_polynomial_l1_norm_add_le (X i) (∑ i ∈ s, X i)
      rw [variable_is_weight_one] at this
      omega
  simpa using key Finset.univ

theorem L_le_size_L (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)

theorem bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (total_coeff_degree : P.totalDegree ≤ b)
    (hnorm : mv_polynomial_coefficient_sum_abs P ≤ b) : choice_admissibility X b P :=
  ⟨total_coeff_degree, hnorm.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))⟩

theorem monotone_in_Y_bound {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b') (hP : choice_admissibility X b P) :
    choice_admissibility X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

variable {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ}

theorem germ_monotone {L' k k' : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (hL : L ≤ L') (hk : L' + threshold_power a k' ≤ L + threshold_power a k) :
    𝒢.valuation_compatibility_state_machine_expansion a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (monotone_in_Y_bound (by have := h.2.2.1; omega) (size_monotone_inductive_step_arithmetic hk) hs)⟩

variable [CharZero F]

theorem germ_sum_extension (hR : germ_closure_properties_height_bound_roth_theorem_2) (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (t : ι → 𝒢.K) (ht : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (t i)) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (∑ i, t i) := by
  classical
  have h := (hR F 𝒢 a X L).2.2.2.1 ι t (∑ i, MvPolynomial.X i) hs h_a_le_l hX (hι.trans (Nat.lt_two_pow_self).le) ht
    (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 hX ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by
      rw [MvPolynomial.totalDegree_X]; have := floor_exp_lower_bound L; omega))
      (weight_sum_X_le_card.trans (hι.trans (h_a_le_l.trans (L_le_size_L L)))))
  simpa [map_sum, MvPolynomial.aeval_X] using h

theorem aeval_preserves_g_predicate (hR : germ_closure_properties_height_bound_roth_theorem_2) (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) ℤ) (total_coeff_degree : P.totalDegree ≤ 2) (hnorm : mv_polynomial_coefficient_sum_abs P ≤ 2) {x y : 𝒢.K} (hx : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L x)
    (hy : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L y) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (aeval ![x, y] P) :=
  (hR F 𝒢 a X L).2.2.2.1 (Fin 2) ![x, y] P hs h_a_le_l hX
    (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha) (fun l => by fin_cases l <;> assumption)
    (bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 hX (total_coeff_degree.trans (floor_exp_lower_bound L)) (hnorm.trans (floor_exp_lower_bound L)))

theorem size_bound_sub (hR : germ_closure_properties_height_bound_roth_theorem_2) (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L x) (hy : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L y) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (x - y) := by
  have h := aeval_preserves_g_predicate hR hs h_a_le_l hX ha (MvPolynomial.X 0 + -MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg]))
    ((mv_polynomial_l1_norm_add_le _ _).trans (by simp [variable_is_weight_one, mv_polynomial_l1_norm_neg])) hx hy
  simpa [sub_eq_add_neg] using h

theorem size_bound_mul (hR : germ_closure_properties_height_bound_roth_theorem_2) (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L x) (hy : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L y) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (x * y) := by
  have h := aeval_preserves_g_predicate hR hs h_a_le_l hX ha (MvPolynomial.X 0 * MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])) (by rw [weight_X_mul_X_eq_one]; omega)
    hx hy
  simpa using h

end bounded_height_framework_2.V.height_bound_roth_theorem.norm_boundedness_and_linear_algebra
