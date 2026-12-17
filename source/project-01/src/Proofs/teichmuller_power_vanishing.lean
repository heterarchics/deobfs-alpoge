module
public import Proofs.witt_vector_filtration_14
public import Auxiliary.witt_vector_teichmuller

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring
open valuation_weight_filtration bounded_height_framework_2.height_bound_implications.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_sub_vanishing_tail {n : ℕ} (a x : WittVector p S) (hx : witt_verschiebung_teichmuller.Z n x) {j : ℕ} (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem teichmuller_power_vanishing [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) : witt_verschiebung_teichmuller.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact witt_verschiebung_teichmuller.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem witt_vector_teichmuller_power_identity (n : ℕ) (D : WittVector p S) :
    D * witt_partial_sum n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : witt_partial_sum n D = ∑ k ∈ Finset.range n, (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold witt_partial_sum
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0))) (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring

open bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring in
theorem bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.witt_vector_teichmuller_alias : bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.teichmuller_multiplicative_property := by
  intro p _ S _ _ n D j hj
  rw [witt_vector_teichmuller_power_identity, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine coeff_sub_vanishing_tail _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i)) (teichmuller_power_vanishing hE n)
