module

public import Proofs.sieve_density_frobenius
public import Proofs.ideal_norm_counting

@[expose] public section

namespace additive_combinatorics_sieve

open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable def ideal_norm_power (P : Ideal (𝓞 K)) (w : ℂ) : ℂ :=
  if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

theorem summable_norm_pow_real {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ (absNorm P.1 : ℝ) ^ (-s) :=
  (zeta_function_summable K hs).comp_injective
    (i := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥}))
    fun P Q h ↦ by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h

theorem summable_ideal_norm_power {w : ℂ} (hw : 1 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ ideal_norm_power K P.1 w := by
  refine (summable_norm_pow_real K hw).of_norm_bounded fun P ↦ ?_
  unfold ideal_norm_power
  split_ifs
  · rw [Complex.norm_natCast_cpow_of_pos (nonzero_ideal_positive_norm K ⟨P.1, P.2.2⟩), Complex.neg_re]
  · rw [norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

abbrev prime_norm_ideals : Type _ :=
  {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // (absNorm P.1).Prime}

noncomputable def prime_norm_ideal_to_prime (x : prime_norm_ideals K) : Nat.Primes := ⟨absNorm x.1.1, x.2⟩

noncomputable def prime_norm_ideal_equiv (p : Nat.Primes) :
    {x : prime_norm_ideals K // prime_norm_ideal_to_prime K x = p} ≃
      {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} where
  toFun x := ⟨x.1.1.1, x.1.1.2.1, congrArg Subtype.val x.2⟩
  invFun P := ⟨⟨⟨P.1, P.2.1, nonzero_norm_implies_nonzero_ideal K P.2.2 p.2.ne_zero⟩, by rw [P.2.2]; exact p.2⟩,
    Subtype.ext P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance finite_primes_of_given_norm (p : Nat.Primes) :
    Finite {x : prime_norm_ideals K // prime_norm_ideal_to_prime K x = p} := by
  have : Finite {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} :=
    Finite.of_injective (fun P ↦ (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // absNorm I = p}))
      fun P Q h ↦ Subtype.ext (by simpa using h)
  exact Finite.of_equiv _ (prime_norm_ideal_equiv K p).symm

theorem zeta_function_prime_ideal_decomposition {w : ℂ} (hw : 1 < w.re) :
    ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ideal_norm_power K P.1 w =
      ∑' p : Nat.Primes, (splitting_count_number_field K p : ℂ) * (p : ℂ) ^ (-w) := by
  have h1 : ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ideal_norm_power K P.1 w =
      ∑' x : prime_norm_ideals K, (absNorm x.1.1 : ℂ) ^ (-w) := by
    rw [← Subtype.val_injective.tsum_eq (f := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      ideal_norm_power K P.1 w) fun P hP ↦ ?_]
    · exact tsum_congr fun x ↦ by simp [ideal_norm_power, x.2]
    · by_contra h
      apply hP
      have hn : ¬ (absNorm P.1).Prime := fun hp ↦ h ⟨⟨P, hp⟩, rfl⟩
      simp [ideal_norm_power, hn]
  have hs : Summable fun x : prime_norm_ideals K ↦ (absNorm x.1.1 : ℂ) ^ (-w) := by
    refine ((summable_norm_pow_real K hw).comp_injective Subtype.val_injective).of_norm_bounded
      fun x ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (nonzero_ideal_positive_norm K ⟨x.1.1, x.1.2.2⟩), Complex.neg_re]
    rfl
  have h2 := ((Equiv.sigmaFiberEquiv (prime_norm_ideal_to_prime K)).hasSum_iff.mpr hs.hasSum).sigma
    fun p ↦ (Summable.of_finite).hasSum
  rw [h1, ← h2.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hc : ∀ y : {x : prime_norm_ideals K // prime_norm_ideal_to_prime K x = p},
      (absNorm ((Equiv.sigmaFiberEquiv (prime_norm_ideal_to_prime K)) ⟨p, y⟩).1.1 : ℂ) ^ (-w) =
        (p : ℂ) ^ (-w) := fun y ↦ by
    have h3 : absNorm y.1.1.1 = (p : ℕ) := congrArg Subtype.val y.2
    show (absNorm y.1.1.1 : ℂ) ^ (-w) = _
    rw [h3]
  refine (tsum_congr hc).trans ?_
  rw [tsum_const, nsmul_eq_mul, Nat.card_congr (prime_norm_ideal_equiv K p)]
  rfl

end additive_combinatorics_sieve
