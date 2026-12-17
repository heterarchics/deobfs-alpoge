import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.units_to_integers_surjection
import Proofs.unit_quotient_homomorphism
import Proofs.index_bound_power_hom
import Proofs.torsion_quotient_ring_bound
import Proofs.subgroup_index_bound
import Proofs.congruence_unit_subgroup

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem cyclotomic_ideal_index_bound {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k).index ≠ 0 ∧
      (nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k).index ≤
        n ^ 2 * Ideal.absNorm p ^ artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  have : p.IsPrime := hp.isPrime
  have h_exists_17 : artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k ≤ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p 0 :=
    artin_l_frobenius.congruence_subgroups_units.congruence_subgroup_monotone p (Nat.zero_le k)
  have hz : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hn⟩ : 𝓞 K) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      RingOfIntegers.coe_injective
  obtain ⟨g, hg⟩ := valuation_index_bounds.surjection_from_units_to_integers_ker_containment p hp
  obtain ⟨f, hf⟩ := valuation_index_bounds.exists_hom_ker_le_subgroup p hp k
  have hpk : p ^ k ≠ ⊥ :=
    pow_ne_zero _ (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  have : Finite (𝓞 K ⧸ p ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ hpk
  have : Finite (𝓞 K ⧸ p ^ k)ˣ := inferInstance
  obtain ⟨h1, h2⟩ := valuation_index_bounds.index_bound_pow_homomorphism n f _ hf
  have h3 := valuation_index_bounds.n_torsion_bound_in_quotient_ring hn hz p hp k hk.le
  obtain ⟨h4, h5⟩ := valuation_index_bounds.subgroup_index_bound_valuation_index_bounds hn g _ _ hg h_exists_17 h1
  refine ⟨h4, h5.trans ?_⟩
  calc n * ((powMonoidHom n : _ →* _).range ⊔
          (artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k).subgroupOf (artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p 0)).index
      ≤ n * (n * Ideal.absNorm p ^ artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p) :=
        Nat.mul_le_mul_left _ (h2.trans h3)
    _ = _ := by ring

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
