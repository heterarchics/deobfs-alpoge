module
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.prime_ideal_element_existence

variable {L : Type} [Field L] [NumberField L]

theorem exists_element_in_prime_not_in_square (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (h_q_prime_3 : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯 := by
  classical
  have zero_character_bounded_denominator : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.2.ne_zero
  have hI0 : Ideal.span {((q₀ : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmem : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 →
      𝔯 ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset := by
    intro 𝔯 r_in_factors hr
    exact Multiset.mem_toFinset.2
      ((Ideal.mem_normalizedFactors_iff hI0).2 ⟨r_in_factors, (Ideal.span_singleton_le_iff_mem _).2 hr⟩)
  have h_ne_bot_5 : 𝔮 ≠ ⊥ := by
    rintro rfl
    exact zero_character_bounded_denominator ((Submodule.mem_bot _).1 hq)
  obtain ⟨π₀, hπ₀, h_pi_exists⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self 𝔮 h_ne_bot_5 h_q_prime_3.ne_top 2 le_rfl)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset) id
    (fun 𝔯 => if 𝔯 = 𝔮 then 2 else 1)
    (fun 𝔯 r_in_factors => UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 (Multiset.mem_toFinset.1 r_in_factors))
    (fun _ _ _ _ hij => hij)
    (fun 𝔯 => if (𝔯 : Ideal (𝓞 L)) = 𝔮 then π₀ else 1)
  have h_y_minus_pi_in_sq : y - π₀ ∈ 𝔮 ^ 2 := by simpa using hy 𝔮 (hmem 𝔮 h_q_prime_3 hq)
  refine ⟨y, ?_, ?_, ?_⟩
  · have h1 : y - π₀ ∈ 𝔮 := Ideal.pow_le_self two_ne_zero h_y_minus_pi_in_sq
    simpa using 𝔮.add_mem h1 hπ₀
  · intro hy2
    exact h_pi_exists (by simpa using (𝔮 ^ 2).sub_mem hy2 h_y_minus_pi_in_sq)
  · intro 𝔯 r_in_factors hr kernel_nonzero h_kernel_nonzero_4
    have h1 : y - 1 ∈ 𝔯 := by simpa [kernel_nonzero] using hy 𝔯 (hmem 𝔯 r_in_factors hr)
    have h2 : (1 : 𝓞 L) ∈ 𝔯 := by simpa using 𝔯.sub_mem h_kernel_nonzero_4 h1
    exact r_in_factors.ne_top ((Ideal.eq_top_iff_one _).2 h2)

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.prime_ideal_element_existence
