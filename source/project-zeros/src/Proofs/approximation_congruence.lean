module
public import Mathlib

@[expose] public section

open NumberField

namespace additive_combinatorics_sieve.Field

variable {L : Type*} [Field L] [NumberField L]

theorem approximation_unit_congruence {P : ℕ} (hP : P.Prime) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h_witness_3_3 : (P : 𝓞 L) ∈ 𝔓) (N : ℕ) :
    ∃ ε : 𝓞 L, ε - 1 ∈ 𝔓 ^ N ∧
      ∀ h_prime_ideal_2 : Ideal (𝓞 L), h_prime_ideal_2.IsPrime → (P : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε ∈ h_prime_ideal_2 ^ N := by
  classical
  have hP0 : (P : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne_zero
  have h_deformation : Ideal.span {(P : 𝓞 L)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  let s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(P : 𝓞 L)})).toFinset
  have h_prime_in_s : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (P : 𝓞 L) ∈ Q → Q ∈ s := fun Q hQ hPQ =>
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff h_deformation).mpr
      ⟨hQ, (Ideal.span_singleton_le_iff_mem _).mpr hPQ⟩)
  have prime_in_s : 𝔓 ∈ s := h_prime_in_s 𝔓 inferInstance h_witness_3_3
  obtain ⟨ε, hε⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ => N)
    (fun Q hQ => UniqueFactorizationMonoid.prime_of_normalized_factor Q
      (Multiset.mem_toFinset.mp hQ))
    (fun _ _ _ _ hij => hij) (fun Q => if (Q : Ideal (𝓞 L)) = 𝔓 then 1 else 0)
  refine ⟨ε, by simpa using hε 𝔓 prime_in_s, fun Q hQ hPQ kernel_nonzero_2 => ?_⟩
  simpa [kernel_nonzero_2] using hε Q (h_prime_in_s Q hQ hPQ)

end additive_combinatorics_sieve.Field
