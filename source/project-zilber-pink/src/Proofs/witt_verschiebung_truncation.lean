import Proofs.witt_vector_weight_filtration_3
import Auxiliary.witt_teichmuller_twist

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_3

section teichmuller_lift_valuation_subring_residue_3
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem verschiebung_iterate_coeff_below (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact verschiebung_iterate_coeff_below x (by omega)

theorem witt_vector_verschiebung_power_decomposition [CharP R p] (x : WittVector p R) :
    ∀ m : ℕ, ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
      obtain ⟨y, hy⟩ := witt_vector_verschiebung_power_decomposition x m
      refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
      have h := WittVector.iterate_verschiebung_mul y x m 1
      simp only [Function.iterate_one] at h
      rw [pow_succ, hy, h]

theorem witt_vector_truncate_verschiebung_power_zero [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := witt_vector_verschiebung_power_decomposition x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, verschiebung_iterate_coeff_below y i.2]
  simp

theorem witt_vector_truncate_congruent_integers [CharP R p] (n : ℕ) {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (a : WittVector p R) = WittVector.truncate n (b : WittVector p R) := by
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp h
  have hp : WittVector.truncate n ((p : WittVector p R) ^ n) = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_p_pow_eq_zero p R (Nat.ne_of_lt i.2)]
    simp
  have hb : (b : WittVector p R) = a + (p : WittVector p R) ^ n * d := by
    have : b = a + (p : ℤ) ^ n * d := by linarith
    rw [this]
    push_cast
    ring
  rw [hb, map_add, map_mul, hp, zero_mul, add_zero]

end teichmuller_lift_valuation_subring_residue_3

section binomial
variable {A : Type*} [CommRing A]

theorem nilpotent_inverse_binomial_identity {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) * m ^ i = 1 := by
  obtain _ | n := n
  · have eval_sum_result : (1 : A) = 0 := by simpa using hm
    haveI := subsingleton_of_zero_eq_one eval_sum_result.symm
    exact Subsingleton.elim _ _
  let a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have ha0 : ∀ k, a k 0 = 1 := fun k => by simp [a]
  have recurrence_eq : ∀ k i, a (k + 1) (i + 1) + a (k + 1) i = a k (i + 1) := by
    intro k i
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = (k + i) + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hz : ∀ i, a 0 (i + 1) = 0 := by
    intro i
    simp only [a]
    rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    intro k
    rw [Finset.sum_range_succ', ha0, pow_zero, mul_one]
  have reduce_polynomial_identity_to_S : ∀ k, (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    intro k
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : m * (a (k + 1) n * m ^ n) = 0 := by rw [mul_left_comm, ← pow_succ', hm, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← recurrence_eq k i]
    ring
  change (1 + m) ^ k * ∑ i ∈ Finset.range (n + 1), a k i * m ^ i = 1
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, reduce_polynomial_identity_to_S, ih]

end binomial

end bounded_height_framework.E.diophantine_approximation_main_3
