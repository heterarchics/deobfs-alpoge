module
public import Proofs.witt_vector_coefficients_7
public import Auxiliary.witt_vector_truncation_pow

@[expose] public section

namespace bounded_height_framework.height_bound_implications.differential_operator_structure

theorem witt_vector_truncate_iff_coeff_agree_witt_coefficient_bounds {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (m : ℕ) (x y : WittVector p A) :
    (∀ j ≤ m, x.coeff j = y.coeff j) ↔ WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y := by
  constructor
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.mp i.isLt)
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1))) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem int_toNat_mod_pow_identity_witt_coefficient_bounds_2 (e : ℤ) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    e.toNat % p ^ m = ((e % (p : ℤ) ^ m).toNat + (-e).toNat) % p ^ m := by
  have hn : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have h1 : ((e % (p : ℤ) ^ m).toNat : ℤ) = e % (p : ℤ) ^ m := Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  have h2 := Int.toNat_sub_toNat_neg e
  rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Nat.cast_add, h1, Nat.cast_pow, Int.emod_add_emod]
  congr 1
  linarith

theorem comm_ring_unit_cancellation {R : Type} [CommRing R] {X u' v c a w y : R} {N P r : ℕ}
    (h : X * (c * v) ^ N = (c * v) ^ P * u') (frame_derivative_formula : v ^ P = v ^ (r + N)) (hc : c * a = 1) (hw : v * w = 1) :
    y * X = v ^ r * (y * c ^ P * a ^ N * u') := by
  have h1 : (c * a) ^ N = 1 := by rw [hc, one_pow]
  have h2 : (c * a * (v * w)) ^ N = 1 := by rw [hc, hw, one_mul, one_pow]
  linear_combination (a * w) ^ N * (y * h + y * c ^ P * u' * frame_derivative_formula - y * c ^ P * u' * v ^ (r + N) * h1) -
    (y * X - v ^ r * (y * c ^ P * a ^ N * u')) * h2

theorem witt_vector_teichmuller_identity_for_all_primes : ∀ (p : ℕ) [Fact p.Prime], witt_vector_teichmuller_coefficient_identity p := by
  intro p _ A _ _ m e x u u' x' a _ hu h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have key : u = WittVector.teichmuller p (u.coeff 0) * (WittVector.teichmuller p a * u) := by
    rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have cons_le_sum_pairs : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hu]
  generalize WittVector.teichmuller p a * u = v at key cons_le_sum_pairs ⊢
  generalize u.coeff 0 = c at key hu ⊢
  subst key
  rw [witt_vector_truncate_iff_coeff_agree_witt_coefficient_bounds] at h ⊢
  simp only [map_mul, map_pow] at h ⊢
  refine comm_ring_unit_cancellation (w := WittVector.truncate (m + 1) v ^ (p ^ m - 1)) h ?_ ?_ ?_
  · rw [← map_pow, ← map_pow, valuation_weight_filtration.witt_vector_truncation_pow.truncate_pow_mod_pow cons_le_sum_pairs e.toNat, valuation_weight_filtration.witt_vector_truncation_pow.truncate_pow_mod_pow cons_le_sum_pairs (_ + _),
      int_toNat_mod_pow_identity_witt_coefficient_bounds_2 e hp m]
  · rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp m), ← map_pow, valuation_weight_filtration.unit_witt_vector_frobenius_truncation cons_le_sum_pairs]

end bounded_height_framework.height_bound_implications.differential_operator_structure
