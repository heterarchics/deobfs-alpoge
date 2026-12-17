module
public import Proofs.local_embedding_valuation_approx

@[expose] public section

open scoped BigOperators

namespace bounded_height_framework.height_bound_implications.Loc

open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_coprime_eq_one {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {m : ℕ}
    (hm : Nat.Coprime q m) : w.valuation L (m : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 hm
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : (x : 𝓞 L) * (q : 𝓞 L) + (y : 𝓞 L) * (m : 𝓞 L) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hxy
    push_cast at this
    exact this
  rw [← h1]
  exact add_mem (Ideal.mul_mem_left _ _ hq.2) (Ideal.mul_mem_left _ _ hmem)

theorem valuation_nat_eq_pow_padicValNat {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {m : ℕ} (hm : m ≠ 0) :
    w.valuation L (m : L) = w.valuation L (q : L) ^ padicValNat q m := by
  rw [← Nat.factorization_def m hq.1]
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m q]
  rw [Nat.cast_mul, map_mul, Nat.cast_pow, map_pow,
    valuation_coprime_eq_one hq (Nat.coprime_ordCompl hq.1 hm), mul_one]

theorem valuation_int_eq_pow_padicValNat {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {z : ℤ} (hz : z ≠ 0) :
    w.valuation L (z : L) = w.valuation L (q : L) ^ padicValNat q z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using valuation_nat_eq_pow_padicValNat hq (m := n) (by omega)
  · simpa [Valuation.map_neg] using valuation_nat_eq_pow_padicValNat hq (m := n) (by omega)

theorem nonzero_rational_valuation_one {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    w.valuation L (r : L) = w.valuation L (q : L) ^ padicValRat q r := by
  have zero_character_bounded_denominator : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  rw [Rat.cast_def, map_div₀, valuation_int_eq_pow_padicValNat hq (Rat.num_ne_zero.2 hr), valuation_nat_eq_pow_padicValNat hq r.den_nz,
    ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ zero_character_bounded_denominator]
  rfl

theorem local_coefficient_valuation_main_result : coeff_valuation_implies_valuation := by
  intro L _ _ ι _ Φ w q B N a hq hB total_coeff_degree hcoeff i
  have height_of_finite_family_nonneg : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have height_eq_one_when_in_ring : w.valuation L (q : L) ≤ 1 := by
    simpa using w.valuation_le_one (K := L) (q : 𝓞 L)
  have anti : ∀ {m n : ℤ}, m ≤ n → w.valuation L (q : L) ^ n ≤ w.valuation L (q : L) ^ m :=
    fun h => zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 height_of_finite_family_nonneg) height_eq_one_when_in_ring h
  have hρ : w.valuation L (Φ.ρ i) ≤ w.valuation L (q : L) ^ (-(B : ℤ)) := by
    have := hB.1 i
    unfold valuation_le_power_local_embedding_approximation at this
    rwa [map_zpow₀] at this
  unfold valuation_le_power_local_embedding_approximation
  rw [map_zpow₀, aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  by_cases hk : a.coeff k = 0
  · simp [hk]
  · have orthogonality_condition : k < Fintype.card ι := by
      have := (le_degree_of_ne_zero hk).trans_lt total_coeff_degree
      exact_mod_cast this
    have h_k_lt_z : (k : ℤ) ≤ Fintype.card ι := by exact_mod_cast orthogonality_condition.le
    have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
    rw [Rat.smul_def, map_mul, map_pow, nonzero_rational_valuation_one hq hk]
    calc w.valuation L (q : L) ^ padicValRat q (a.coeff k) * w.valuation L (Φ.ρ i) ^ k
        ≤ w.valuation L (q : L) ^ (N + Fintype.card ι * B) *
            (w.valuation L (q : L) ^ (-(B : ℤ))) ^ k :=
          mul_le_mul' (anti (hcoeff k hk)) (pow_le_pow_left' hρ k)
      _ = w.valuation L (q : L) ^ (N + Fintype.card ι * B + -(B : ℤ) * k) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ height_of_finite_family_nonneg]
      _ ≤ w.valuation L (q : L) ^ N := anti (by nlinarith)

end bounded_height_framework.height_bound_implications.Loc
