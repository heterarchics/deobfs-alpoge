import Proofs.prime_power_norm_div

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
private lemma pair_vanishes_at_nonunit (P : Nat.Primes) (τ : 𝓞 𝔽 →+* witt_vector_over_Zp P) (a : 𝓞 𝔽)
    (h : ¬ IsUnit (τ a)) : Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩ a = 0 := by
  by_contra h'
  exact h (WittVector.isUnit_of_coeff_zero_ne_zero (τ a) (by simpa [Pair.lift_zmod_equidistribution_approximation] using h'))

theorem card_bound_by_padic_valuation (prime : unramified_embedding_separation_algebraic_number_theory_minkowski_2) (P : Nat.Primes) (a : 𝓞 𝔽) (s : Finset (𝓞 𝔽 →+* witt_vector_over_Zp P))
    (ha : a ≠ 0) (hs : ∀ τ ∈ s, ¬ IsUnit (τ a)) : s.card ≤ padicValInt P (Algebra.norm ℤ a) := by
  classical
  let ψ : (𝓞 𝔽 →+* witt_vector_over_Zp P) → (𝓞 𝔽 →+* algebraic_closure_zmod P) := fun τ => Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩
  have hinj : Set.InjOn ψ s := fun τ _ τ' _ h => (prime 𝔽 P).2 τ τ' fun x => by
    simpa [ψ, Pair.lift_zmod_equidistribution_approximation] using congrArg (fun f => f x) h
  let K := s.image fun τ => RingHom.ker (ψ τ)
  have hmem : ∀ 𝔭 ∈ K, a ∈ 𝔭 ∧ Prime 𝔭 := by
    intro 𝔭 h_intro_var_8
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h_intro_var_8
    have a_tau_in_set : a ∈ RingHom.ker (ψ τ) := RingHom.mem_ker.2 (pair_vanishes_at_nonunit P τ a (hs τ hτ))
    refine ⟨a_tau_in_set, Ideal.prime_of_isPrime ?_ (RingHom.ker_isPrime _)⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at a_tau_in_set
    exact ha a_tau_in_set
  have hcard : s.card = ∑ 𝔭 ∈ K, (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card :=
    Finset.card_eq_sum_card_image _ s
  have eval_homogeneous_division_equivalence : ∀ 𝔭 ∈ K, (P : ℕ) ^ (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card ∣ Ideal.absNorm 𝔭 := by
    intro 𝔭 _
    have h := prime_power_divides_abs_norm P 𝔭 ((s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).image ψ) (by
      intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hτ).2)
    rwa [Finset.card_image_of_injOn (hinj.mono fun τ hτ => (Finset.mem_filter.1 hτ).1)] at h
  have H_product_rule : ∏ 𝔭 ∈ K, 𝔭 ∣ Ideal.span {a} :=
    Finset.prod_primes_dvd _ (fun 𝔭 h => (hmem 𝔭 h).2)
      fun 𝔭 h => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem 𝔭 h).1)
  have hnorm : (P : ℕ) ^ s.card ∣ (Algebra.norm ℤ a).natAbs := by
    rw [hcard, ← Finset.prod_pow_eq_pow_sum, ← Ideal.absNorm_span_singleton]
    refine (Finset.prod_dvd_prod_of_dvd _ _ eval_homogeneous_division_equivalence).trans ?_
    rw [← map_prod]
    exact map_dvd Ideal.absNorm H_product_rule
  have kernel_nonzero : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  exact ((padicValInt_dvd_iff s.card _).1 (Int.natCast_dvd.2 (by simpa using hnorm))).resolve_left kernel_nonzero

end bounded_height_framework.algebraic_number_theory_minkowski
