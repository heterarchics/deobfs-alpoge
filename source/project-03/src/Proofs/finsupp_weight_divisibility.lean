module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

private theorem weight_of_wt_finsupp (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt]

private theorem nondivisible_variable_support {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R} (i : Fin 2)
    (h : ¬ (X i : MvPolynomial (Fin 2) R) ∣ f) : ∃ m ∈ f.support, m i = 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨∑ m ∈ f.support, monomial (m - Finsupp.single i 1) (f.coeff m), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (hc m hm)
  rw [show (X i : MvPolynomial (Fin 2) R) = monomial (Finsupp.single i 1) 1 from rfl, monomial_mul, one_mul,
    add_tsub_cancel_of_le hle]

theorem product_divides_delta_weighted_homogeneity_frobenius_approximation_2 : product_divides_delta_weighted_homogeneity_frobenius_approximation_3 := by
  intro a b δ Φ hD
  rcases hD.p_prime_in_ring with ⟨rfl, rfl⟩ | ⟨h0, h1⟩
  · simp
  · obtain ⟨m, hm, hm0⟩ := nondivisible_variable_support 0 h0
    obtain ⟨n, hn, hn1⟩ := nondivisible_variable_support 1 h1
    have e1 := hD.iso (mem_support_iff.1 hm)
    have e2 := hD.iso (mem_support_iff.1 hn)
    rw [weight_of_wt_finsupp, hm0] at e1
    rw [weight_of_wt_finsupp, hn1] at e2
    have hb : b ∣ δ := ⟨m 1, by rw [← e1]; ring⟩
    have ha : a ∣ δ := ⟨n 0, by rw [← e2]; ring⟩
    exact hD.frobenius_composition.mul_dvd_of_dvd_of_dvd ha hb

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
