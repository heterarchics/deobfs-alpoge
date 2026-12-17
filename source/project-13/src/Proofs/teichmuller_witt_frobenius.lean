import Proofs.witt_vector_char_poly
import Proofs.witt_vector_evaluation
import Proofs.witt_vector_variables
import Auxiliary.witt_vector_teichmuller

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem sum_geom_factorization {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem teichmuller_power_decomposition {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * witt_vector_char_poly_partial_sum n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := sum_geom_factorization (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) =
      D := by abel
  rw [e] at h
  exact h

theorem teichmuller_remainder_vanishes {S : Type} [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : valuation_weight_filtration.witt_verschiebung_teichmuller.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have house_pow_le_pow_house : ∀ m : ℕ, valuation_weight_filtration.witt_verschiebung_teichmuller.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul ih h1
  exact house_pow_le_pow_house n j hj

theorem truncate_frobenius_times_teichmuller {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * witt_vector_char_poly_partial_sum n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact teichmuller_remainder_vanishes n D hj
  rw [teichmuller_power_decomposition, map_sub, hz, map_zero, sub_zero]

theorem frobenius_preserves_weighted_homogeneous {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m D) : valuation_weight_filtration.coeff_in_filter_scaled Φ ((n : ℤ) - 1) m (witt_vector_char_poly_partial_sum n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := valuation_weight_filtration.coeff_in_filter_scaled.norm_bound_teichmuller h0
  have hs : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.tag_negate
  have hneg : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (-1 : WittVector p S) := (valuation_weight_filtration.coeff_in_filter_scaled.one_2 (Φ := Φ) (m := m)).tag_negate
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).approx_eq_gamma (by omega)

end Inverse

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
