import Proofs.witt_vector_variables
import Auxiliary.witt_vector_teichmuller

noncomputable section

namespace multivariate_polynomial_homogeneous

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient (witt_truncate_eq_iff)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def witt_frobenius_factor (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

theorem witt_frobenius_factor_mul (n : ℕ) (D : WittVector p S) :
    D * witt_frobenius_factor n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
    (WittVector.teichmuller p (D.coeff 0)) n
  have e : witt_frobenius_factor n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
        WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) :=
    Finset.sum_congr rfl fun k _ => by rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]; ring
  rw [e]
  linear_combination (-1 : WittVector p S) * h

private theorem neg_diff_coeff_zero (D : WittVector p S) :
    (-(D - WittVector.teichmuller p (D.coeff 0))).coeff 0 = 0 := by
  change WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
  rw [map_neg, map_sub]
  change -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]

private theorem nilpotent_power_coeff_vanishes [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0)
    {n j : ℕ} (hj : j < n) : (E ^ n).coeff j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    exact valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul (fun i hi => ih hi) (fun i hi => by rwa [Nat.lt_one_iff.1 hi]) j hj

theorem truncate_frobenius_factor [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * witt_frobenius_factor n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) = 0 := by
    rw [← map_zero (WittVector.truncate n)]
    exact witt_truncate_eq_iff.2 fun j hj => by
      rw [WittVector.zero_coeff]
      exact nilpotent_power_coeff_vanishes (neg_diff_coeff_zero D) hj
  rw [witt_frobenius_factor_mul, map_sub, hz, sub_zero]

theorem coeff_frobenius_factor_eq [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ} (hj : j < n) :
    (D * witt_frobenius_factor n D).coeff j = (WittVector.teichmuller p (D.coeff 0) ^ n).coeff j :=
  witt_truncate_eq_iff.1 (truncate_frobenius_factor n D) j hj

theorem frobenius_factor_map {S' : Type} [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (witt_frobenius_factor n D) = witt_frobenius_factor n (WittVector.map f D) := by
  simp only [witt_frobenius_factor, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
    WittVector.map_teichmuller, WittVector.map_coeff]

theorem frobenius_factor_truncate_congr {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (witt_frobenius_factor n D) = WittVector.truncate m (witt_frobenius_factor n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := witt_truncate_eq_iff.1 h 0 hm
  simp only [witt_frobenius_factor, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem frobenius_factor_verschiebung {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m D) : valuation_weight_filtration.coeff_in_filter_scaled Φ ((n : ℤ) - 1) m (witt_frobenius_factor n D) := by
  have ht : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (WittVector.teichmuller p (D.coeff 0)) :=
    valuation_weight_filtration.coeff_in_filter_scaled.witt_vector_predicate_teichmuller (by simpa using hD 0 (Nat.zero_le _))
  have hs : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.tag_negate
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  exact (((valuation_weight_filtration.coeff_in_filter_scaled.one_2.tag_negate.pow k).mul (ht.pow (n - 1 - k))).mul (hs.pow k)).approx_eq_gamma (by omega)

end multivariate_polynomial_homogeneous
