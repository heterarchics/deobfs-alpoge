module

public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section
open scoped NumberField
namespace spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds
open additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L]

theorem quotient_card_is_prime_power_exponent (p : Pair (𝓞 L)) :
    ∃ f : ℕ, 1 ≤ f ∧ Nat.card (𝓞 L ⧸ RingHom.ker p.ι) = (p.P : ℕ) ^ f := by
  classical
  have hPp : (p.P : ℕ).Prime := p.P.2
  have hmem : ((p.P : ℕ) : 𝓞 L) ∈ RingHom.ker p.ι := prime_in_ker p.ι
  have kernel_nonzero_2 : RingHom.ker p.ι ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hmem
    exact hPp.ne_zero hmem
  have hprime : (RingHom.ker p.ι).IsPrime := RingHom.ker_isPrime p.ι
  have : (RingHom.ker p.ι).IsMaximal := hprime.isMaximal kernel_nonzero_2
  let : Field (𝓞 L ⧸ RingHom.ker p.ι) := Ideal.Quotient.field _
  have : Finite (𝓞 L ⧸ RingHom.ker p.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ kernel_nonzero_2
  let : Fintype (𝓞 L ⧸ RingHom.ker p.ι) := Fintype.ofFinite _
  have : CharP (𝓞 L ⧸ RingHom.ker p.ι) (p.P : ℕ) := by
    rw [CharP.charP_iff_prime_eq_zero hPp]
    have := (Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker p.ι)).2 hmem
    simpa using this
  obtain ⟨n, -, hcard⟩ := FiniteField.card (𝓞 L ⧸ RingHom.ker p.ι) (p.P : ℕ)
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hcard]⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds

end
