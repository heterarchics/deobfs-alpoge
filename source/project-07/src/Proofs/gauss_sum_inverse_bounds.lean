module
public import Proofs.det_one_matrix_counting

@[expose] public section

namespace gauss_sum_counting_bounds

theorem inverse_lower_bound (p : ℕ) (c₀ : ZMod p) (l : ℕ) : p ≤ p_plus_inverse_val p c₀ l :=
  Nat.le_add_right _ _

theorem inverse_upper_bound {p : ℕ} [NeZero p] (c₀ : ZMod p) (l : ℕ) : p_plus_inverse_val p c₀ l < 2 * p := by
  have := ZMod.val_lt (c₀ * (l : ZMod p)⁻¹)
  unfold p_plus_inverse_val
  omega

theorem inverse_times_l_equals_c0 {p : ℕ} [Fact p.Prime] (c₀ : ZMod p) {l : ℕ} (hl : (l : ZMod p) ≠ 0) :
    ((p_plus_inverse_val p c₀ l * l : ℕ) : ZMod p) = c₀ := by
  have hcop : l.Coprime p := by
    refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_))
    rwa [← ZMod.natCast_eq_zero_iff]
  unfold p_plus_inverse_val
  push_cast
  rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (l : ZMod p),
    ZMod.coe_mul_inv_eq_one l hcop, mul_one]

theorem coprime_inverse_times_prime {p : ℕ} (hp : p.Prime) {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) {l : ℕ}
    (hl : l.Prime) (intertwining_structured_decomposition_partition_3 : p < l) : p.Coprime (p_plus_inverse_val p c₀ l * l) := by
  have := Fact.mk hp
  have h_last_bound : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact intertwining_structured_decomposition_partition_3.ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  rw [hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, inverse_times_l_equals_c0 c₀ h_last_bound]
  exact hc₀

theorem injective_inverse_times_prime {p : ℕ} [NeZero p] (c₀ : ZMod p) :
    Set.InjOn (fun l => p_plus_inverse_val p c₀ l * l) {l | l.Prime ∧ 2 * p ≤ l} := by
  intro l hl l' hl' h
  simp only at h
  have hdvd : l ∣ p_plus_inverse_val p c₀ l' * l' := h ▸ dvd_mul_left l _
  rcases hl.1.dvd_mul.1 hdvd with hc | hc
  · have hpos : 0 < p_plus_inverse_val p c₀ l' :=
      lt_of_lt_of_le (NeZero.pos p) (inverse_lower_bound p c₀ l')
    have := Nat.le_of_dvd hpos hc
    have := inverse_upper_bound c₀ l'
    have := hl.2
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hl.1 hl'.1).1 hc

end gauss_sum_counting_bounds
