module

public import Proofs.artin_l_function_series
public import Proofs.galois_fiber_structure

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem height_restriction_normal_subfield {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsGalois K L] [IsGalois K M] (φ : Gal(L/K) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    averaged_galois_character_sum (L := M) (fun g => φ (AlgEquiv.restrictNormalHom L g)) v j = averaged_galois_character_sum φ v j := by
  classical
  obtain ⟨c, hc, last_component_7⟩ := galois_fiber_structure.galois_fiber_constant_cardinality (L := L) (M := M) v j
  have hA := galois_fiber_structure.galois_finite_level_set (L := M) v j
  have hB := galois_fiber_structure.galois_finite_level_set (L := L) v j
  have hmaps : ∀ x ∈ hA.toFinset, galois_fiber_structure.map_ideal_pair_to_galois_pair L x ∈ hB.toFinset := fun x hx => by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact galois_fiber_structure.map_preserves_level_set hx
  have hcard : ∀ y ∈ hB.toFinset,
      (hA.toFinset.filter (fun x => galois_fiber_structure.map_ideal_pair_to_galois_pair L x = y)).card = c := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    rw [← last_component_7 y hy, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [galois_fiber_structure.fiber_of_map_over_level_set]
  have hsum : ∀ y ∈ hB.toFinset, ∑ x ∈ hA.toFinset with galois_fiber_structure.map_ideal_pair_to_galois_pair L x = y,
      φ (AlgEquiv.restrictNormalHom L x.2) = (c : ℂ) * φ y.2 := by
    intro y hy
    rw [Finset.sum_congr rfl (g := fun _ => φ y.2) (fun x hx => by
      rw [← (Finset.mem_filter.1 hx).2]; rfl), Finset.sum_const, hcard y hy, nsmul_eq_mul]
  unfold averaged_galois_character_sum
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB,
    Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hsum, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_comm (hB.toFinset.card : ℂ)]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0)

end spectral_character_approximation.galois_l_function
