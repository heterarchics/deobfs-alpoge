module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem deriv_power_divisibility {R : Type*} [CommRing R] {h x : MvPolynomial (Fin 2) R} (m : ℕ)
    (hx : h ^ (m + 1) ∣ x) : h ^ m ∣ pderiv 0 x := by
  obtain ⟨e, rfl⟩ := hx
  have : pderiv 0 (h ^ (m + 1) * e) = h ^ m * (h * pderiv 0 e + ((m : MvPolynomial (Fin 2) R) + 1) * pderiv 0 h * e) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  rw [this]
  exact dvd_mul_right _ _

theorem twisted_derivative_step_down_vanishing (h_lev_derivation : lev_and_derivation) : step_down_one := by
  intro p _ a b r h om Q hG hI
  obtain ⟨s, w, n, c, hs, h_approx_cond_2, hc, hQ⟩ := hI
  obtain ⟨u, v, g, w', -, -, -, hom⟩ := hG
  haveI : DecompositionMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
  have hL : ∀ f g : poly_over_mv_poly p, twisted_derivative_operator p b (f * g) = twisted_derivative_operator p b f * g + f * twisted_derivative_operator p b g :=
    fun f g => (h_lev_derivation p a b 0 f g).2.2.1
  let approximation_height_bounds : poly_over_mv_poly p →+ poly_over_mv_poly p := AddMonoidHom.mk' (twisted_derivative_operator p b) (fun f g => (h_lev_derivation p a b 0 f g).2.2.2)
  have h_n_ne_zero_2 : ∀ x : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, twisted_derivative_operator p b (Polynomial.C x) = Polynomial.C (pderiv 0 x) := by
    intro x
    simp [twisted_derivative_operator, Polynomial.sum_C_index, Polynomial.monomial_zero_left]
  have hN1 : twisted_derivative_operator p b 1 = 0 := by simpa using h_n_ne_zero_2 1
  have h_exp_bound_6 : ∀ j : ℕ, twisted_derivative_operator p b (om ^ (j + 1)) = ((j : poly_over_mv_poly p) + 1) * om ^ j * twisted_derivative_operator p b om := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hL, ih]
      push_cast
      ring
  set c0 : ℕ → mv_poly_ring_weighted_homogeneity_frobenius_approximation p := fun j => if j ≤ n then c j else 0 with hc0_2
  have derivation_valuation_transfer_from_hypotheses : c0 (n + 1) = 0 := by simp [hc0_2]
  have hc0 : ∀ j, h ^ (r - p * j) ∣ c0 j := by
    intro j
    by_cases hj : j ≤ n
    · simp only [hc0_2, hj, if_true]; exact hc j
    · simp only [hc0_2, hj, if_false]; exact dvd_zero _
  have h_log_height_nonneg_2 : Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
    rw [hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hc0_2, this, if_true]
  have h_summable_norm_2 : twisted_derivative_operator p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) =
      ∑ j ∈ Finset.range (n + 1), (Polynomial.C (pderiv 0 (c0 j)) * om ^ j +
        Polynomial.C (c0 (j + 1)) * ((j : poly_over_mv_poly p) + 1) * om ^ j * twisted_derivative_operator p b om) := by
    change approximation_height_bounds _ = _
    rw [map_sum]
    simp only [approximation_height_bounds, AddMonoidHom.mk'_apply, hL, h_n_ne_zero_2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, hN1, derivation_valuation_transfer_from_hypotheses]
    simp only [mul_zero, add_zero, map_zero, zero_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_exp_bound_6]; ring
  refine ⟨s * s, w + w, n, fun j => s * pderiv 0 (c0 j) - pderiv 0 s * c0 j +
    s * (((j : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)), hs.mul hs, h_approx_cond_2.mul_left h_approx_cond_2, ?_, ?_⟩
  · intro j
    refine dvd_add (dvd_sub (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left
      (dvd_trans (pow_dvd_pow h (by omega)) (hc0 j)) _)) ?_
    · by_cases hm : r - p * j = 0
      · rw [show r - 1 - p * j = 0 by omega, pow_zero]; exact one_dvd _
      · apply deriv_power_divisibility
        rw [show r - 1 - p * j + 1 = r - p * j by omega]
        exact hc0 j
    · have hd : h ^ (r - 1 - p * j) ∣ c0 (j + 1) * h ^ (p - 1) := by
        refine dvd_trans ?_ (mul_dvd_mul_right (hc0 (j + 1)) _)
        rw [← pow_add]
        apply pow_dvd_pow
        rw [mul_add, mul_one]
        generalize p * j = q
        omega
      have e : s * (((j : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)) =
          (s * ((j : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) + 1) * g) * (c0 (j + 1) * h ^ (p - 1)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hd _
  · calc Polynomial.C (s * s) * twisted_derivative_operator p b Q
        = Polynomial.C s * twisted_derivative_operator p b (Polynomial.C s * Q) -
            Polynomial.C (pderiv 0 s) * (Polynomial.C s * Q) := by
          rw [hL, h_n_ne_zero_2, map_mul]; ring
      _ = Polynomial.C s * twisted_derivative_operator p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) -
            Polynomial.C (pderiv 0 s) * ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
          rw [h_log_height_nonneg_2]
      _ = _ := by
          rw [h_summable_norm_2, hom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one]
          ring

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
