import Proofs.polynomial_system_height

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def witt_vector_frobenius_coeff_map (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

def coeff_zero_pow_frobenius (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) :
    number_field_height_closure.witt_polynomial_ring K n ι :=
  (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

theorem witt_frobenius_coeff_eq_pow {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [CommRing S] [CharP S p]
    (y : WittVector p S) : witt_vector_frobenius_coeff_map p n S y = y.coeff 0 ^ p ^ (n - 1) :=
  rfl

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
