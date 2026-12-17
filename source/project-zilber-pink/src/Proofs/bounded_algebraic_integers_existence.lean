module
public import Proofs.field_aut_filtration
public import Proofs.galois_field_data_construction
public import Proofs.ideal_power_containment
public import Proofs.unramified_frobenius_count
public import Proofs.galois_entropy_invariance

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NumberField BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
open additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_bounded_algebraic_integers (w : main_construction_data_additive_combinatorics_sieve L) (p₀ : transcendental_witness L) (hs : (p₀.1.P : ℕ) ∈ additive_combinatorics_sieve.totally_split_primes_set L) (R : ℕ) (hR : 0 < R)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) :
    ∃ π : ℕ → 𝓞 L, (∀ k, NumberField.house (π k : L) ≤ w.supported_by_K_only ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ∧
      (∀ k < R, p₀.1.ι (field_aut_switch R τ₀ τ₁ (R - 1 - k) • π k) = 0) ∧
      ∀ e : ℕ, 1 ≤ e → Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range R,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
        (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R}) ≤ (p₀.1.P : ℕ) ^ R := by
  classical
  let 𝔮 : (L ≃ₐ[ℚ] L) → Ideal (𝓞 L) := fun σ =>
    Ideal.comap (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) (RingHom.ker p₀.1.ι)
  have hmem : ∀ σ x, x ∈ 𝔮 σ ↔ p₀.1.ι (σ • x) = 0 := fun _ _ => Iff.rfl
  have hprime : ∀ σ, (𝔮 σ).IsPrime := fun σ => by
    haveI := RingHom.ker_isPrime p₀.1.ι
    exact Ideal.comap_isPrime _ _
  have hq : ∀ σ, ((p₀.1.P : ℕ) : 𝓞 L) ∈ 𝔮 σ := fun σ => by
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_natCast]
    exact prime_in_ker _
  have over_field : ∀ σ, 𝔮 σ ∈ (Ideal.span {(((p₀.1.P : ℕ) : ℤ))}).primesOver (𝓞 L) := fun σ => by
    refine ⟨hprime σ, ⟨?_⟩⟩
    refine (prime_span_is_maximal p₀.1.P.2).eq_of_le ?_ ?_
    · haveI := hprime σ
      exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ Ideal.comap _ _
      rw [Ideal.mem_comap, map_natCast]
      exact hq σ
  have hnorm : ∀ σ, Ideal.absNorm (𝔮 σ) = (p₀.1.P : ℕ) := fun σ =>
    (prime_ideal_abs_norm_eq_P_unramified hs (over_field σ)).1
  obtain ⟨a, ha, main_implication_one_holds_number_theoretic_transfer, hao, homogeneous_degree⟩ :=
    additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.exists_element_in_prime_not_square_with_house_bound (w.entropy_admissible.galois_invariance_of_property 1) p₀.1.P (𝔮 τ₀) (hprime τ₀) (hq τ₀)
  obtain ⟨b, hb, hb2, hbo, b_is_homogeneous⟩ :=
    additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.exists_element_in_prime_not_square_with_house_bound (w.entropy_admissible.galois_invariance_of_property 1) p₀.1.P (𝔮 τ₁) (hprime τ₁) (hq τ₁)
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    exacts [homogeneous_degree, b_is_homogeneous]
  · intro k hk
    by_cases h0 : k = 0
    · have hl : field_aut_switch R τ₀ τ₁ (R - 1 - k) = τ₀ := by
        unfold field_aut_switch
        rw [if_pos (by omega)]
      dsimp only
      rw [hl, if_pos h0]
      exact (hmem τ₀ a).1 ha
    · have hl : field_aut_switch R τ₀ τ₁ (R - 1 - k) = τ₁ := by
        unfold field_aut_switch
        rw [if_neg (by omega)]
      dsimp only
      rw [hl, if_neg h0]
      exact (hmem τ₁ b).1 hb
  · intro e he
    exact additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.absNorm_bound_of_special_elements p₀.1.P e R (fun k => if k = 0 then a else b) (𝔮 τ₀) (𝔮 τ₁)
      (hnorm τ₀) (hnorm τ₁) he (by omega) ⟨ha, main_implication_one_holds_number_theoretic_transfer⟩
      (fun k from_membership _ => by rw [if_neg (by omega)]; exact ⟨hb, hb2⟩)
      (fun 𝔯 h1 h2 h3 => hao 𝔯 h1 h2 h3)
      (fun k from_membership _ 𝔯 h1 h2 h3 => by rw [if_neg (by omega)]; exact hbo 𝔯 h1 h2 h3)

end additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
