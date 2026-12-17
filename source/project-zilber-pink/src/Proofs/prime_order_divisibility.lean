import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.cyclotomic_prime_divisor

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

theorem prime_order_divisibility_existence {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (B : ℕ) :
    ∃ Q : ℕ, Q.Prime ∧ B < Q ∧ ¬ Q ∣ N ∧ ∃ j : ℕ, Odd j ∧ orderOf (N : ZMod Q) = n * j := by
  obtain ⟨j, h_tail_sup_map, hj⟩ := Nat.exists_infinite_primes (max (B + 1) (n + 8))
  have h_valuation_bound_14 : B < j := by have := le_max_left (B + 1) (n + 8); omega
  have h_n_plus_eight_le_j : n + 8 ≤ j := le_trans (le_max_right _ _) h_tail_sup_map
  have hjn : n < j := by omega
  obtain ⟨Q, hQ, hdvd, hnd⟩ := exists_prime_divisor_of_cyclotomic_not_dividing_index hN hn hj (by omega) hjn
  have : Fact Q.Prime := ⟨hQ⟩
  have kernel_nonzero : ((n * j : ℕ) : ZMod Q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
  have : NeZero ((n * j : ℕ) : ZMod Q) := ⟨kernel_nonzero⟩
  have h0 : (((Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) : ℤ) : ZMod Q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd
  have bounded_integral_power_and_root : (Polynomial.cyclotomic (n * j) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map]
    rw [show ((N : ℕ) : ZMod Q) = (Int.castRingHom (ZMod Q)) ((N : ℕ) : ℤ) by simp]
    rw [Polynomial.eval₂_hom]
    simpa using h0
  have hprim : IsPrimitiveRoot (N : ZMod Q) (n * j) := Polynomial.isRoot_cyclotomic_iff.mp bounded_integral_power_and_root
  have h_nj_ne_zero : n * j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.mul_pos hn hj.pos)
  have valuation_bound_submodule_2 : (N : ZMod Q) ≠ 0 := hprim.ne_zero h_nj_ne_zero
  have add_order_eq_n_2 : orderOf (N : ZMod Q) = n * j := hprim.eq_orderOf.symm
  have q_divides_mapped : n * j ∣ Q - 1 := add_order_eq_n_2 ▸ ZMod.orderOf_dvd_card_sub_one valuation_bound_submodule_2
  have card_lower_bound_3 : 2 ≤ Q := hQ.two_le
  have hle : n * j ≤ Q - 1 := Nat.le_of_dvd (by omega) q_divides_mapped
  have h_degree_bound_4 : j ≤ n * j := Nat.le_mul_of_pos_left j hn
  refine ⟨Q, hQ, by omega, ?_, j, hj.odd_of_ne_two (by omega), add_order_eq_n_2⟩
  intro h_sign_map
  exact valuation_bound_submodule_2 ((ZMod.natCast_eq_zero_iff N Q).mpr h_sign_map)

end

end artin_l_frobenius

end invariant_function_structure
