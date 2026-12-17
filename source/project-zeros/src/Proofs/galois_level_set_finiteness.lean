module

public import Proofs.artin_l_function_series

@[expose] public section

namespace spectral_character_approximation.galois_l_function.galois_level_set_finiteness

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem galois_finite_level_set [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (prime_ideal_frobenius_condition_set (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    (Set.finite_univ (α := Gal(L/K)))).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, hc, -⟩
  exact ⟨⟨hQ, ⟨hc.symm⟩⟩, Set.mem_univ _⟩

variable (L) in
theorem finite_fibers_under_comap (p : HeightOneSpectrum (𝓞 K)) :
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal}.Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p.asIdeal).preimage
    (f := HeightOneSpectrum.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact HeightOneSpectrum.ext hab
  · intro v boolean_component_weight
    exact ⟨v.isPrime, ⟨boolean_component_weight.symm⟩⟩

theorem galois_action_preserves_level_set [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 L) × Gal(L/K)} (hx : x ∈ prime_ideal_frobenius_condition_set (L := L) v j) (τ : Gal(L/K)) :
    (x.1.comap (MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) τ⁻¹), τ * x.2 * τ⁻¹) ∈
      prime_ideal_frobenius_condition_set (L := L) v j := by
  obtain ⟨hP, hc, hf⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, ?_⟩
  · rw [Ideal.comap_comap, ← hc]
    congr 1
    ext a
    simp [smul_algebraMap]
  · intro y
    rw [Ideal.mem_comap]
    have := hf (τ⁻¹ • y)
    simpa [smul_sub, smul_pow', mul_smul] using this

section Lift

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

noncomputable def restrict_galois_to_rationals (h : Gal(M/K)) : Gal(M/ℚ) :=
  AlgEquiv.ofRingEquiv (f := h.toRingEquiv) (fun q => by simp)

theorem restrict_galois_to_rationals_witness (h : Gal(M/K)) : restrict_galois_to_rationals h ∈ decomposition_subgroup K M := fun x => h.commutes x

theorem restrict_then_forget_is_identity (h : Gal(M/K)) : elem_of_decomposition_subgroup ⟨restrict_galois_to_rationals h, restrict_galois_to_rationals_witness h⟩ = h := by
  ext; rfl

theorem forget_then_restrict_is_identity (g : decomposition_subgroup K M) : restrict_galois_to_rationals (elem_of_decomposition_subgroup g) = g := by
  ext; rfl

theorem restrict_galois_action_agrees (h : Gal(M/K)) (y : 𝓞 M) : restrict_galois_to_rationals h • y = h • y :=
  RingOfIntegers.ext rfl

theorem forget_galois_action_agrees (g : decomposition_subgroup K M) (y : 𝓞 M) : elem_of_decomposition_subgroup g • y = (g : Gal(M/ℚ)) • y :=
  RingOfIntegers.ext rfl

theorem galois_group_cardinality_equals_degree [IsGalois K M] : Nat.card (decomposition_subgroup K M) = Module.finrank K M := by
  rw [← IsGalois.card_aut_eq_finrank]
  refine Nat.card_congr (Equiv.ofBijective elem_of_decomposition_subgroup ⟨fun a b hab => ?_, fun h =>
    ⟨⟨restrict_galois_to_rationals h, restrict_galois_to_rationals_witness h⟩, restrict_then_forget_is_identity h⟩⟩)
  apply Subtype.ext
  rw [← forget_then_restrict_is_identity a, ← forget_then_restrict_is_identity b, hab]

theorem algebra_map_composition_transitivity :
    (algebraMap (𝓞 K) (𝓞 M)).comp (algebraMap (𝓞 ℚ) (𝓞 K)) = algebraMap (𝓞 ℚ) (𝓞 M) := by
  ext a
  change algebraMap K M (algebraMap ℚ K (a : ℚ)) = algebraMap ℚ M (a : ℚ)
  exact DFunLike.congr_fun
    (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K)) (algebraMap ℚ M)) _

end Lift

section Norm

variable {K : Type} [Field K] [NumberField K]

theorem card_quotient_eq_abs_norm (I : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem height_one_norm_bound (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

end Norm

end spectral_character_approximation.galois_l_function.galois_level_set_finiteness
