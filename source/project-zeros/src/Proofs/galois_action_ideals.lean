module

public import Proofs.galois_restriction_fiber_2

@[expose] public section

namespace spectral_character_approximation.galois_l_function.galois_fiber_structure

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

namespace galois_action_equivalence

theorem galois_fixes_base_ring_elements (g : Gal(M/K)) (a : 𝓞 K) :
    g • algebraMap (𝓞 K) (𝓞 M) a = algebraMap (𝓞 K) (𝓞 M) a := by
  apply RingOfIntegers.ext
  change g (algebraMap K M (a : K)) = algebraMap K M (a : K)
  exact g.commutes _

def galois_action_on_ideal_gal_pair (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) :=
  (τ • x.1, τ * x.2 * τ⁻¹)

theorem galois_action_left_inverse (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    galois_action_on_ideal_gal_pair τ⁻¹ (galois_action_on_ideal_gal_pair τ x) = x := by
  refine Prod.ext (inv_smul_smul τ x.1) ?_
  change τ⁻¹ * (τ * x.2 * τ⁻¹) * τ⁻¹⁻¹ = x.2
  group

theorem galois_action_right_inverse (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    galois_action_on_ideal_gal_pair τ (galois_action_on_ideal_gal_pair τ⁻¹ x) = x := by
  refine Prod.ext (smul_inv_smul τ x.1) ?_
  change τ * (τ⁻¹ * x.2 * τ⁻¹⁻¹) * τ⁻¹ = x.2
  group

def galois_equiv_on_ideal_gal_pair (τ : Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) ≃ Ideal (𝓞 M) × Gal(M/K) where
  toFun := galois_action_on_ideal_gal_pair τ
  invFun := galois_action_on_ideal_gal_pair τ⁻¹
  left_inv := galois_action_left_inverse τ
  right_inv := galois_action_right_inverse τ

theorem galois_action_preserves_set_membership [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {y : Ideal (𝓞 L) × Gal(L/K)} (τ : Gal(M/K)) {x : Ideal (𝓞 M) × Gal(M/K)}
    (hx : x ∈ fiber_of_map_over_level_set M v j y) :
    galois_action_on_ideal_gal_pair τ x ∈ fiber_of_map_over_level_set M v j (lift_to_power L τ • y.1, lift_to_power L τ * y.2 * (lift_to_power L τ)⁻¹) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
  subst h4
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (τ • x.1).IsPrime
    exact (Ideal.IsPrime.smul_iff τ).2 h1
  · ext a
    change algebraMap (𝓞 K) (𝓞 M) a ∈ τ • x.1 ↔ a ∈ v.asIdeal
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, galois_fixes_base_ring_elements, ← h2, Ideal.mem_comap]
  · intro z
    change (τ * x.2 * τ⁻¹) • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ τ • x.1
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', ← mul_smul]
    have hg : τ⁻¹ * (τ * x.2 * τ⁻¹) = x.2 * τ⁻¹ := by group
    rw [hg, mul_smul]
    exact h3 _
  · change (Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) (τ • x.1), lift_to_power L (τ * x.2 * τ⁻¹)) =
      (lift_to_power L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1, lift_to_power L τ * lift_to_power L x.2 * (lift_to_power L τ)⁻¹)
    refine Prod.ext ?_ ?_
    · ext b
      change algebraMap (𝓞 L) (𝓞 M) b ∈ τ • x.1 ↔ b ∈ lift_to_power L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        Ideal.mem_comap, ← map_inv, restrict_commutes_with_algebra_map]
    · change lift_to_power L (τ * x.2 * τ⁻¹) = lift_to_power L τ * lift_to_power L x.2 * (lift_to_power L τ)⁻¹
      rw [map_mul, map_mul, map_inv]

end galois_action_equivalence

open galois_action_equivalence in
theorem galois_action_preserves_set_cardinality [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) (τ : Gal(M/K)) :
    (fiber_of_map_over_level_set M v j (lift_to_power L τ • y.1, lift_to_power L τ * y.2 * (lift_to_power L τ)⁻¹)).ncard =
      (fiber_of_map_over_level_set M v j y).ncard := by
  have hS : fiber_of_map_over_level_set M v j y =
      galois_equiv_on_ideal_gal_pair τ ⁻¹' fiber_of_map_over_level_set M v j (lift_to_power L τ • y.1, lift_to_power L τ * y.2 * (lift_to_power L τ)⁻¹) := by
    ext x
    constructor
    · intro hx
      exact galois_action_preserves_set_membership τ hx
    · intro hx
      have hx' : galois_action_on_ideal_gal_pair τ x ∈ fiber_of_map_over_level_set M v j (lift_to_power L τ • y.1, lift_to_power L τ * y.2 * (lift_to_power L τ)⁻¹) := hx
      have h := galois_action_preserves_set_membership τ⁻¹ hx'
      have hy : ((lift_to_power L τ⁻¹ • (lift_to_power L τ • y.1, lift_to_power L τ * y.2 * (lift_to_power L τ)⁻¹).1,
          lift_to_power L τ⁻¹ * (lift_to_power L τ • y.1, lift_to_power L τ * y.2 * (lift_to_power L τ)⁻¹).2 * (lift_to_power L τ⁻¹)⁻¹) :
            Ideal (𝓞 L) × Gal(L/K)) = y := by
        rw [map_inv]
        refine Prod.ext (inv_smul_smul (lift_to_power L τ) y.1) ?_
        change (lift_to_power L τ)⁻¹ * (lift_to_power L τ * y.2 * (lift_to_power L τ)⁻¹) * (lift_to_power L τ)⁻¹⁻¹ = y.2
        group
      rw [galois_action_left_inverse, hy] at h
      exact h
  rw [hS, Set.ncard_preimage_of_injective_subset_range (galois_equiv_on_ideal_gal_pair τ).injective
    (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

end spectral_character_approximation.galois_l_function.galois_fiber_structure
