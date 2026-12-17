module

public import Proofs.artin_l_function_series
public import Proofs.height_one_ideal_norm
public import Proofs.prime_ideal_frobenius_2
public import Proofs.arith_frob_characterization

@[expose] public section

namespace spectral_character_approximation.galois_l_function.euler_product_convergence

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem galois_sum_formula (φ : Gal(M/ℚ) → ℂ) (v : HeightOneSpectrum (𝓞 ℚ))
    (boolean_component_weight : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M) (j : ℕ) (hj : 1 ≤ j) :
    ∑ c : Gal(M/ℚ), (additive_combinatorics_sieve.arith_frob_density M c (Ideal.absNorm v.asIdeal) : ℂ) * φ (c ^ j) =
      averaged_galois_character_sum (K := ℚ) φ v j := by
  classical
  have hp : (Ideal.absNorm v.asIdeal).Prime := height_one_ideal_abs_norm_prime v
  have hcard : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  set p := Ideal.absNorm v.asIdeal with poly_map_exists
  set S : Set (Ideal (𝓞 M)) := (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) with h_s_def_2
  have hS : S.Finite := rational_pair_above_threshold.primes_over_p_finite hp
  have hex : ∀ Q : Ideal (𝓞 M), ∃ σ : Gal(M/ℚ), Q ∈ S → IsArithFrobAt ℤ σ Q := fun Q => by
    by_cases hQ : Q ∈ S
    · obtain ⟨σ, hσ⟩ := rational_pair_above_threshold.exists_arith_frob_at hp hQ
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h hQ⟩
  choose fr hfr using hex
  have arith_frob_iff : ∀ Q ∈ S, ∀ c : Gal(M/ℚ), IsArithFrobAt ℤ c Q ↔ c = fr Q := by
    intro Q hQ c
    have h1 := arithmetic_frobenius.arith_frob_characterization hp boolean_component_weight hQ (hfr Q hQ) 1 c
    rw [pow_one, pow_one] at h1
    rw [← h1]
    simp only [AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply, rational_pair_above_threshold.residue_card_over_p_eq_p hp hQ]
  have hinj : Function.Injective (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) :=
    fun _ _ h => congrArg Prod.fst h
  have hF : prime_ideal_frobenius_condition_set (L := M) v j = (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) '' S := by
    ext ⟨Q, g⟩
    simp only [prime_ideal_frobenius_condition_set, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    rw [hcard]
    constructor
    · rintro ⟨hQp, h_q_exists_5, hg⟩
      have hQ : Q ∈ S := (rational_pair_above_threshold.prime_over_iff_comap_height_one v Q).1 ⟨hQp, h_q_exists_5⟩
      exact ⟨Q, hQ, rfl, ((arithmetic_frobenius.arith_frob_characterization hp boolean_component_weight hQ (hfr Q hQ) j g).1 hg).symm⟩
    · rintro ⟨Q', hQ', rfl, rfl⟩
      obtain ⟨hQp, h_q_exists_5⟩ := (rational_pair_above_threshold.prime_over_iff_comap_height_one v Q').2 hQ'
      exact ⟨hQp, h_q_exists_5, (arithmetic_frobenius.arith_frob_characterization hp boolean_component_weight hQ' (hfr Q' hQ') j _).2 rfl⟩
  have h_log_cubed_eq_2 : ∀ c : Gal(M/ℚ), (additive_combinatorics_sieve.arith_frob_density M c p : ℂ) =
      ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) / (hS.toFinset.card : ℂ) := by
    intro c
    have e1 : Nat.card {P : Ideal (𝓞 M) // P ∈ S ∧ IsArithFrobAt ℤ c P} =
        (hS.toFinset.filter (fun Q => fr Q = c)).card := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => ⟨h.1, ((arith_frob_iff P h.1 c).1 h.2).symm⟩,
          fun h => ⟨h.1, (arith_frob_iff P h.1 c).2 h.2.symm⟩⟩)
    have e2 : Nat.card {P : Ideal (𝓞 M) // P ∈ S} = hS.toFinset.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
    rw [additive_combinatorics_sieve.arith_frob_density, ite_eq_left ⟨hp, boolean_component_weight⟩, e1, e2]
    push_cast
    rfl
  have last_component_7 : ∑ Q ∈ hS.toFinset, φ (fr Q ^ j) =
      ∑ c : Gal(M/ℚ), ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) * φ (c ^ j) := by
    rw [← Finset.sum_fiberwise hS.toFinset fr (fun Q => φ (fr Q ^ j))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun Q hQ => by rw [(Finset.mem_filter.1 hQ).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [averaged_galois_character_sum, hF, finsum_mem_image hinj.injOn, Set.ncard_image_of_injective S hinj,
    finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card S hS, last_component_7, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h_log_cubed_eq_2 c]
  ring

end spectral_character_approximation.galois_l_function.euler_product_convergence
