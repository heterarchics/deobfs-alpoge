module
public import Proofs.germ_properties
public import Proofs.mv_poly_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds

namespace deoption_derivative_bounds

variable {σ K : Type} [Field K] (y : σ → K)

def deoption_polynomial (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

theorem deoption_eval_commutes (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (deoption_polynomial y P).eval x = aeval (fun o : Option σ ↦ o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [deoption_polynomial]
  | add p q hp hq => simp_all [deoption_polynomial]
  | mul_X p n hp => cases n <;> simp_all [deoption_polynomial]

theorem deoption_commutes_with_derivative_deoption_derivative_bounds (P : MvPolynomial (Option σ) ℤ) :
    deoption_polynomial y (pderiv none P) = (deoption_polynomial y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [deoption_polynomial]
  | add p q hp hq => simp_all [deoption_polynomial]
  | mul_X p n hp => cases n <;> simp_all [deoption_polynomial, Derivation.leibniz] <;> ring

theorem deoption_commutes_with_iterated_derivative (P : MvPolynomial (Option σ) ℤ) (k : ℕ) :
    deoption_polynomial y ((pderiv none)^[k] P) = Polynomial.derivative^[k] (deoption_polynomial y P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', deoption_commutes_with_derivative_deoption_derivative_bounds, ih]

theorem iterated_derivative_degree_bound {τ : Type} (i : τ) (P : MvPolynomial τ ℤ) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ P.totalDegree ∧
      mv_polynomial_l1_norm_polynomial_l1_norm_height ((pderiv i)^[k] P) ≤ P.totalDegree ^ k * mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(pderiv_total_degree_le_sub_one _ i).trans ih.1, (max_coeff_pderiv_le _ i).trans ?_⟩
    calc _ ≤ P.totalDegree * (P.totalDegree ^ k * mv_polynomial_l1_norm_polynomial_l1_norm_height P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (k + 1) * mv_polynomial_l1_norm_polynomial_l1_norm_height P := by ring

theorem power_inequality {X c k : ℕ} (hX : 2 ≤ X) (hc : 1 ≤ c) (hk : k ≤ c) :
    c ^ k * X ^ c ≤ X ^ (c * c) := by
  have h1 : c ≤ X ^ (c - 1) :=
    calc c ≤ 2 ^ (c - 1) := by
          have := Nat.lt_two_pow_self (n := c - 1)
          omega
      _ ≤ X ^ (c - 1) := Nat.pow_le_pow_left hX _
  have h2 : c * c = (c - 1) * c + c := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  calc c ^ k * X ^ c ≤ (X ^ (c - 1)) ^ c * X ^ c := by
        refine Nat.mul_le_mul_right _ ?_
        calc c ^ k ≤ c ^ c := Nat.pow_le_pow_right hc hk
          _ ≤ (X ^ (c - 1)) ^ c := Nat.pow_le_pow_left h1 c
    _ = X ^ (c * c) := by rw [← pow_mul, ← pow_add, h2]

theorem size_succ_eq_sq (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

end deoption_derivative_bounds

open deoption_derivative_bounds in
theorem germ_perturbation_existence_main_result : deoption_derivative_bounds := by
  intro X L s K _ _ T f hT hX ⟨P, hP0, ⟨total_coeff_degree, l_ne_one⟩, hPf⟩
  set c := size L with hc
  have hc1 : 1 ≤ c := Nat.one_le_two_pow
  set q := deoption_polynomial T P with hq
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have zero_character_bounded_denominator : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP0)
  have bounded_integral_power_and_root : q.IsRoot f := by rw [Polynomial.IsRoot, hq, deoption_eval_commutes]; exact hPf
  set m := q.rootMultiplicity f with h_m_def
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos zero_character_bounded_denominator).mpr bounded_integral_power_and_root
  have kernel_nonzero : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [h_m_def, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f zero_character_bounded_denominator)
  have unitary_inverse_product : m ≤ c := by
    have m_le_nat_degree : m ≤ q.natDegree := by
      by_contra h
      exact kernel_nonzero (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine m_le_nat_degree.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans total_coeff_degree
  have log_height_upper_bound_height_bounds_and_monotonicity : size (L + 1) = c * c := size_succ_eq_sq L
  have hcc : c ≤ c * c := Nat.le_mul_of_pos_left c hc1
  have hbound : ∀ k ≤ c, MainHypothesis X (size (L + 1)) ((pderiv none)^[k] P) := by
    intro k hk
    obtain ⟨h1, h2⟩ := iterated_derivative_degree_bound none P k
    refine ⟨by omega, h2.trans ?_⟩
    rw [log_height_upper_bound_height_bounds_and_monotonicity]
    calc P.totalDegree ^ k * mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ c ^ k * X ^ c :=
          Nat.mul_le_mul (Nat.pow_le_pow_left total_coeff_degree k) l_ne_one
      _ ≤ X ^ (c * c) := power_inequality hX hc1 hk
  refine ⟨(pderiv none)^[m - 1] P, hbound (m - 1) (by omega), fun o ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := iterated_derivative_degree_bound none P (m - 1)
    refine ⟨(pderiv_total_degree_le_sub_one _ o).trans (by omega), (max_coeff_pderiv_le _ o).trans ?_⟩
    rw [log_height_upper_bound_height_bounds_and_monotonicity]
    calc _ ≤ c * (P.totalDegree ^ (m - 1) * mv_polynomial_l1_norm_polynomial_l1_norm_height P) := Nat.mul_le_mul (h1.trans total_coeff_degree) h2
      _ ≤ c * (c ^ (m - 1) * X ^ c) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left total_coeff_degree _) l_ne_one)
      _ = c ^ m * X ^ c := by
          obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
          rw [hd, Nat.add_sub_cancel]
          ring
      _ ≤ X ^ (c * c) := power_inequality hX hc1 unitary_inverse_product
  · rw [← deoption_eval_commutes, deoption_commutes_with_iterated_derivative]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [← hq, ← h_m_def]; omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← deoption_eval_commutes,
      deoption_commutes_with_iterated_derivative, Nat.succ_eq_add_one,   hsucc]
    exact kernel_nonzero

end bounded_height_framework.V.height_bound_roth_theorem
