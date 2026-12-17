module

public import Proofs.artin_l_function_series

@[expose] public section

namespace spectral_character_approximation.galois_l_function.galois_fiber_structure

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

variable (L) in
abbrev lift_to_power [IsGalois K L] : Gal(M/K) →* Gal(L/K) :=
  AlgEquiv.restrictNormalHom L

theorem restrict_commutes_with_algebra_map [IsGalois K L] (g : Gal(M/K)) (y : 𝓞 L) :
    algebraMap (𝓞 L) (𝓞 M) (lift_to_power L g • y) = g • algebraMap (𝓞 L) (𝓞 M) y := by
  apply RingOfIntegers.ext
  change algebraMap L M ((lift_to_power L g) (y : L)) = g (algebraMap L M (y : L))
  exact AlgEquiv.restrictNormal_commutes g L (y : L)

variable (L) in
def map_ideal_pair_to_galois_pair [IsGalois K L] (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 L) × Gal(L/K) :=
  (x.1.comap (algebraMap (𝓞 L) (𝓞 M)), lift_to_power L x.2)

variable (M) in
def fiber_of_map_over_level_set [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : Set (Ideal (𝓞 M) × Gal(M/K)) :=
  {x | x ∈ prime_ideal_frobenius_condition_set (L := M) v j ∧ map_ideal_pair_to_galois_pair L x = y}

theorem map_preserves_level_set [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 M) × Gal(M/K)} (hx : x ∈ prime_ideal_frobenius_condition_set (L := M) v j) :
    map_ideal_pair_to_galois_pair L x ∈ prime_ideal_frobenius_condition_set (L := L) v j := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, fun y => ?_⟩
  · rw [map_ideal_pair_to_galois_pair, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, h2]
  · rw [map_ideal_pair_to_galois_pair, Ideal.mem_comap, map_sub, map_pow, restrict_commutes_with_algebra_map]
    exact h3 _

end

end spectral_character_approximation.galois_l_function.galois_fiber_structure
