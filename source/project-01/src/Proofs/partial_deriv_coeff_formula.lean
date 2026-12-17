module
public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.integral_over_ideal
open MvPolynomial

private theorem pderiv_coeff_formula {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) (t : σ →₀ ℕ) :
    (pderiv i P).coeff t = P.coeff (t + Finsupp.single i 1) * ((t i : R) + 1) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h1 : u = t + Finsupp.single i 1
    · subst h1
      simp [Finsupp.add_apply]
    · simp only [h1, ↓reduceIte, zero_mul]
      split_ifs with h2
      · have hu : u i = 0 := by
          by_contra hu
          apply h1
          rw [← h2]
          exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hu))).symm
        rw [hu, Nat.cast_zero, mul_zero]
      · rfl
  | add p q hp hq =>
    simp [hp, hq, add_mul]

private theorem total_degree_increment {σ : Type} (t : σ →₀ ℕ) (i : σ) :
    ((t + Finsupp.single i 1).sum fun _ e => e) = (t.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem non_independent_has_nonvanishing_derivative_polynomial_eliminability_2 : non_independent_has_nonvanishing_derivative_polynomial_eliminability_3 := by
  intro κ K τ _ _ _ _ x hx
  classical
  have hex : ∃ n, ∃ P : MvPolynomial τ κ, P ≠ 0 ∧ aeval x P = 0 ∧ P.totalDegree = n := by
    rw [algebraicIndependent_iff] at hx
    push Not at hx
    obtain ⟨P, hPx, hP0⟩ := hx
    exact ⟨_, P, hP0, hPx, rfl⟩
  obtain ⟨P, hP0, hPx, h_divides_2⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ Q : MvPolynomial τ κ, Q ≠ 0 → aeval x Q = 0 → P.totalDegree ≤ Q.totalDegree := by
    intro Q hQ hQx
    rw [h_divides_2]
    exact Nat.find_min' hex ⟨Q, hQ, hQx, rfl⟩
  obtain ⟨s, hs, i, hi⟩ : ∃ s ∈ P.support, ∃ i, s i ≠ 0 := by
    by_contra h
    push Not at h
    have hC : P = C (P.coeff 0) := by
      ext m
      rw [coeff_C]
      by_cases hm : (0 : τ →₀ ℕ) = m
      · subst hm
        simp
      · simp only [hm, ↓reduceIte]
        by_contra kernel_nonzero
        exact hm (Finsupp.ext fun j => by rw [Finsupp.zero_apply, h m (mem_support_iff.mpr kernel_nonzero) j])
    have h0 : P.coeff 0 = 0 := by
      rw [hC, aeval_C] at hPx
      exact (map_eq_zero_iff _ (algebraMap κ K).injective).mp hPx
    exact hP0 (by rw [hC, h0, map_zero])
  refine ⟨P, hPx, i, fun hQx => ?_⟩
  have hbound : ∀ t ∈ (pderiv i P).support, (t.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro t ht
    rw [mem_support_iff, pderiv_coeff_formula] at ht
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ht))
    rwa [total_degree_increment] at h
  have hs' : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have height_of_finite_family_nonneg : s - Finsupp.single i 1 ∈ (pderiv i P).support := by
    rw [mem_support_iff, pderiv_coeff_formula, hs']
    exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_add_one_ne_zero _)
  have hpos := hbound _ height_of_finite_family_nonneg
  have hle : (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    apply Finset.sup_le
    intro t ht
    have := hbound t ht
    omega
  have h_log_height_nonneg_2 : pderiv i P ≠ 0 := fun h => by rw [h] at height_of_finite_family_nonneg; simp at height_of_finite_family_nonneg
  have := exists_orthogonal_nilpotent_element _ h_log_height_nonneg_2 hQx
  omega

end bounded_height_framework_2.V.integral_over_ideal
