import Proofs.padic_valuation_integrality
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.contraction_like_map
open NumberField Finset
open Module (finrank)
open E (vector_field_and_frame_conditions)
open lie_adjugation_intertwining.contraction_like_map (ring_hom_extension_exists)
variable {K : Type} [Field K]
open E.ultrametric_frobenius_embedding Polynomial Filter Topology
open scoped IntermediateField
variable [NumberField K]
variable {l : ℕ} [hl : Fact l.Prime]
theorem instance_T [fast_growing_bounds_algebraic.T.Sc] : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.divisor_function_power_bound := fun k => ⟨(k ^ k) ^ 2 ^ k, fun N h => by
  rw [Nat.card_divisors h.ne']
  refine ⟨?_, pow_card_le_prod _ _ 2 fun p c => Nat.succ_le_succ ((Nat.prime_of_mem_primeFactors c).factorization_pos_of_dvd
    h.ne' (Nat.dvd_of_mem_primeFactors c))⟩
  obtain rfl | kappa_injective := k.eq_zero_or_pos
  · simpa using Nat.succ_le_of_lt h
  refine le_trans ?_ (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos kappa_injective) ((card_le_card
    (s := N.primeFactors.filter (· < 2 ^ k)) fun p c => mem_range.2 (mem_filter.1 c).2).trans_eq (card_range _)))
    (Nat.prod_factorization_pow_eq_self h.ne').le)
  rw [Nat.prod_factorization_eq_prod_primeFactors, ← prod_const, prod_filter, ← prod_mul_distrib, ← prod_pow]
  refine prod_le_prod' fun p c => ?_
  generalize N.factorization p = a
  split_ifs with e
  · refine (Nat.pow_le_pow_left ((Nat.lt_mul_div_succ a kappa_injective).trans_le (Nat.mul_le_mul_left k Nat.lt_two_pow_self)) k).trans ?_
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self a k)).trans
      (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors c).two_le a))
  rw [one_mul]
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self k).trans ((pow_right_comm 2 a k).trans_le (Nat.pow_le_pow_left (not_lt.1 e) a))⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.contraction_like_map
