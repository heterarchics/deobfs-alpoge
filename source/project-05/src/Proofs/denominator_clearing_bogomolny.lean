module
public import Proofs.algebraic_height_bounds_4

public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private def scale_rational_by_numerator (n : ℕ) (q : ℚ) : ℤ := q.num * (n / q.den : ℕ)

private theorem scale_rational_eq_mul {n : ℕ} {q : ℚ} (h : q.den ∣ n) :
    (scale_rational_by_numerator n q : ℚ) = q * n := by
  obtain ⟨k, rfl⟩ := h
  rw [scale_rational_by_numerator, Nat.mul_div_cancel_left _ q.den_pos]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

private def clear_denominators_mvpoly (n : ℕ) (Q : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ Q.support, monomial m (scale_rational_by_numerator n (Q.coeff m))

private theorem coeff_of_scaled_mvPoly (n : ℕ) (Q : MvPolynomial (Fin 2) ℚ) (m : Fin 2 →₀ ℕ) :
    (clear_denominators_mvpoly n Q).coeff m = scale_rational_by_numerator n (Q.coeff m) := by
  rw [clear_denominators_mvpoly, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.1 hm]
    simp [scale_rational_by_numerator]

private theorem scaled_mvPoly_int_map {n : ℕ} {Q : MvPolynomial (Fin 2) ℚ}
    (h : ∀ m, (Q.coeff m).den ∣ n) :
    map (Int.castRingHom ℚ) (clear_denominators_mvpoly n Q) = C (n : ℚ) * Q := by
  ext m
  rw [coeff_map, coeff_C_mul, coeff_of_scaled_mvPoly, eq_intCast, scale_rational_eq_mul (h m),
    mul_comm]

private theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {g : ℕ} {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q.totalDegree ≤ g) :
    Q.support.card ≤ (g + 1) ^ 2 := by
  have hle {m : Fin 2 →₀ ℕ} (hm : m ∈ Q.support) (i : Fin 2) : m i ≤ g :=
    ((Finsupp.le_degree i m).trans (le_totalDegree hm)).trans hQ
  calc Q.support.card ≤ (Finset.range (g + 1) ×ˢ Finset.range (g + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) ?_
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle hm 0), Nat.lt_succ_of_le (hle hm 1)⟩
        · intro m _ m' _ hmm'
          simp only [Prod.mk.injEq] at hmm'
          ext i
          fin_cases i
          exacts [hmm'.1, hmm'.2]
    _ = (g + 1) ^ 2 := by simp [sq]

theorem lift_preserves_multivariate_bogomolny_property : lift_preserves_multivariate_property := by
  intro G G' hG g Q hQ total_coeff_degree hcoeff t ht
  have hden (m : Fin 2 →₀ ℕ) : (Q.coeff m).den ∣ g.factorial :=
    Nat.dvd_factorial (Q.coeff m).den_pos (hcoeff m).2
  have is_unit_preserved_under_ring_map := scaled_mvPoly_int_map hden
  set H := clear_denominators_mvpoly g.factorial Q
  have hsupp : H.support ⊆ Q.support := fun m hm ↦ by
    rw [mem_support_iff, coeff_of_scaled_mvPoly] at hm
    rw [mem_support_iff]
    rintro h0
    simp [h0, scale_rational_by_numerator] at hm
  have h_coeff_bound_10 (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ g * g.factorial := by
    rw [coeff_of_scaled_mvPoly, scale_rational_by_numerator, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hcoeff m).1 (Nat.div_le_self _ _)
  have hsum : ∑ m ∈ H.support, (H.coeff m).natAbs ≤ (g + 1) ^ 2 * (g * g.factorial) :=
    calc ∑ m ∈ H.support, (H.coeff m).natAbs ≤ ∑ m ∈ Q.support, (H.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ ≤ Q.support.card * (g * g.factorial) := Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ h_coeff_bound_10 m
      _ ≤ (g + 1) ^ 2 * (g * g.factorial) := Nat.mul_le_mul_right _ (mv_poly_support_card_bound_height_and_support_cardinality_bounds total_coeff_degree)
  have hg₀ : g ≤ G^[0] g := le_rfl
  have hg₁ : g + 1 ≤ G^[1] g := by simpa using hG.1.lower_tail_sup g
  have htwo : 2 ≤ G^[1] g := by
    have := hG.1.grows_at_least_b_plus_two g
    rw [Function.iterate_one]
    omega
  have hsq : (g + 1) ^ 2 ≤ G^[2] g := hG.1.two_pow_q_le_C hg₁ htwo
  have H_product_rule : g * g.factorial ≤ G^[2] g :=
    hG.1.entropy_subadditive (hG.1.up hg₀ (by norm_num)) (hG.1.factorial_leq_growth hg₀)
  have hN : (g + 1) ^ 2 * (g * g.factorial) ≤ G' g := hG.le (hG.1.entropy_subadditive hsq H_product_rule) (by norm_num)
  refine ⟨H, fun h0 ↦ ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [h0, map_zero, eq_comm, mul_eq_zero, C_eq_zero, Nat.cast_eq_zero] at is_unit_preserved_under_ring_map
    exact is_unit_preserved_under_ring_map.elim g.factorial_ne_zero hQ
  · refine (mem_restrictTotalDegree (Fin 2) _ H).mp fun m hm ↦ ?_
    exact ((le_totalDegree (hsupp hm)).trans total_coeff_degree).trans (hG.le hg₀ (by norm_num))
  · exact (hsum.trans hN).trans Nat.lt_two_pow_self.le
  · rw [aeval_def, algebraMap_int_eq, ← eval_map, is_unit_preserved_under_ring_map, eval_mul, ht, mul_zero]

end valuation_height_bounds_4.algebraic_height_bounds
