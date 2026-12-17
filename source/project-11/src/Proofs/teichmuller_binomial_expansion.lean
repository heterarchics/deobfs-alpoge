import Proofs.witt_vector_conjecture
import Proofs.witt_verschiebung_coefficients

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem binomial_expansion_nilpotent_perturbation {A : Type*} [CommRing A] (T V : A) {r m : ℕ}
    (hV : V ^ (m + 1) = 0) (h_m_le_n : m ≤ r) :
    (T + V) ^ r = T ^ (r - m) * ∑ i ∈ Finset.range (m + 1),
        (r.choose i : A) * T ^ (m - i) * V ^ i := by
  rw [add_comm T V, add_pow]
  have hr : r + 1 = (m + 1) + (r - m) := by omega
  rw [hr, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range (r - m), V ^ (m + 1 + x) * T ^ (r - (m + 1 + x)) *
      ((r.choose (m + 1 + x) : ℕ) : A) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [pow_add, hV]
    ring
  rw [h2, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hT : T ^ (r - i) = T ^ (r - m) * T ^ (m - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hT]
  ring

theorem teichmuller_coefficient_decomposition_holds : teichmuller_coeff_decomposition := by
  intro p _ S _ _ r m h_m_le_n u j hj
  have boolean_component_weight : (u - WittVector.teichmuller p (u.coeff 0)).coeff 0 = 0 := teichmuller_subtraction_zeroth_coeff u
  have hvm : WittVector.truncate (m + 1) ((u - WittVector.teichmuller p
      (u.coeff 0)) ^ (m + 1)) = 0 :=
    (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate (m + 1) _).mpr
      (fun i hi => low_coefficients_of_power_vanish boolean_component_weight hi))
  rw [map_pow] at hvm
  have key : WittVector.truncate (m + 1) (u ^ r) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          (u.coeff 0) ^ (r - m) * binomial_expansion_teichmuller p r m u) := by
    rw [show u ^ r = (WittVector.teichmuller p (u.coeff 0) +
        (u - WittVector.teichmuller p (u.coeff 0))) ^ r by
      ring]
    rw [map_pow, map_add, binomial_expansion_nilpotent_perturbation _ _ hvm h_m_le_n, binomial_expansion_teichmuller]
    simp only [map_mul, map_pow, map_sum, map_natCast]
  have h2 := congrArg (fun z : TruncatedWittVector p (m + 1) S =>
      z.coeff ⟨j, Nat.lt_succ_of_le hj⟩) key
  simpa only [WittVector.coeff_truncate] using h2

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
