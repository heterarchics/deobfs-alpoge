module
public import Proofs.algebraic_independence_bounding
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial

namespace bounded_complexity_framework

namespace finite_dg_structure

open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds

variable {τ K : Type} [Field K] (y : τ → K)

def mv_to_univariate_eval_univariate_conversion_bounds (P : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ P).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom

theorem mv_to_univariate_eval_correct (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (mv_to_univariate_eval_univariate_conversion_bounds y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mv_to_univariate_eval_univariate_conversion_bounds]
  | add p q hp hq => simp_all [mv_to_univariate_eval_univariate_conversion_bounds]
  | mul_X p n hp => cases n <;> simp_all [mv_to_univariate_eval_univariate_conversion_bounds]

theorem pderiv_none_is_derivative (P : MvPolynomial (Option τ) ℤ) :
    mv_to_univariate_eval_univariate_conversion_bounds y (pderiv none P) = (mv_to_univariate_eval_univariate_conversion_bounds y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mv_to_univariate_eval_univariate_conversion_bounds]
  | add p q hp hq => simp_all [mv_to_univariate_eval_univariate_conversion_bounds]
  | mul_X p n hp => cases n <;> simp_all [mv_to_univariate_eval_univariate_conversion_bounds, Derivation.leibniz] <;> ring

theorem iterated_pderiv_degree_bound_univariate_conversion_bounds {σ : Type} (i : σ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ g ∧ mv_polynomial_coefficient_sum_abs ((pderiv i)^[k] P) ≤ g ^ k * 2 ^ g := by
  induction k with
  | zero => exact ⟨hP.1, by simpa [mv_polynomial_coefficient_sum_abs] using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(pderiv_total_degree_le_polynomial_l1_norm_height _ i).trans ih.1, (max_coeff_pderiv_le _ i).trans ?_⟩
    calc _ ≤ g * (g ^ k * 2 ^ g) := Nat.mul_le_mul ih.1 ih.2
      _ = g ^ (k + 1) * 2 ^ g := by ring

theorem power_bound_exp {g k : ℕ} (hk : k ≤ g) : g ^ k * 2 ^ g ≤ 2 ^ (g * g + g) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc g ^ k ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left g.lt_two_pow_self.le k
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) hk
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem lift_is_pointwise_bounded {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g * g + g ≤ G' g := by
  have fiber_product_construction : id ≤ G := fun b =>
    ((Nat.le_self_pow (by omega) b).trans (Nat.pow_le_pow_left (by omega) _)).trans (hG.1.2 b)
  calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le fiber_product_construction 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

end finite_dg_structure

theorem lift_preserves_prop_j_bounded_complexity_framework_2 : lift_preserves_prop_j_bounded_complexity_framework_3 := by
  intro G G' hG E g x ⟨H, h_alg_indep_apply, h_second_component_9, h_remaining_7⟩
  set q := finite_dg_structure.mv_to_univariate_eval_univariate_conversion_bounds E.y H with hq
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) :=
    algebraicIndependent_iff_injective_aeval.mp (E.indep.restrictScalars (K := ℚ) Int.cast_injective)
  have zero_character_bounded_denominator : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_alg_indep_apply)
  have bounded_integral_power_and_root : q.IsRoot x := by rw [Polynomial.IsRoot, hq, finite_dg_structure.mv_to_univariate_eval_correct]; exact h_remaining_7
  set m := q.rootMultiplicity x with h_m_def
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos zero_character_bounded_denominator).mpr bounded_integral_power_and_root
  have kernel_nonzero_3 : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [h_m_def, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x zero_character_bounded_denominator)
  have filter_eval_clear_denominator : m ≤ g := by
    have total_coeff_degree : m ≤ q.natDegree := by
      by_contra h
      exact kernel_nonzero_3 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine total_coeff_degree.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans h_second_component_9.1
  have tower_growth_result : ∀ k, finite_dg_structure.mv_to_univariate_eval_univariate_conversion_bounds E.y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', finite_dg_structure.pderiv_none_is_derivative, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := finite_dg_structure.iterated_pderiv_degree_bound_univariate_conversion_bounds none h_second_component_9 (m - 1)
    have hG' := finite_dg_structure.lift_is_pointwise_bounded hG g
    exact ⟨h1.trans (by omega),
      h2.trans ((finite_dg_structure.power_bound_exp (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hG'))⟩
  · rw [← finite_dg_structure.mv_to_univariate_eval_correct, tower_growth_result]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← finite_dg_structure.mv_to_univariate_eval_correct, tower_growth_result, Nat.succ_eq_add_one, hsucc]
    exact kernel_nonzero_3

end bounded_complexity_framework
end bounded_height_framework.V.algebraic_independence_bounding
