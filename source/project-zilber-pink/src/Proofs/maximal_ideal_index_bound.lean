import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.ideal_product_index_bound
import Proofs.ideal_factorization_bounds

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem product_index_bound (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p)
    (h_diff_det_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K M p → m ≤ p)
    (hM : ideal_divisibility_property M fun Q => Q.under (𝓞 K) ∈ T) :
    (∏ p ∈ T ∪ support_function_set K m, congruence_norm_index K M p (summand_weight K m p)) * 2 ^ (complex_places_filter K M).card ≤
      equiv_class_count K M m *
        (restricted_congruence_subgroup K M (T ∪ support_function_set K m) (summand_weight K m)).relIndex (comaximal_congruence_subgroup K (T ∪ support_function_set K m)) := by
  classical
  set S := T ∪ support_function_set K m with h_s_def_3
  set W := restricted_congruence_subgroup K M S (summand_weight K m) with hW
  set E := comaximal_congruence_subgroup K S with hE
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
      have hpi : p.IsPrime := (Ideal.prime_iff_isPrime hpr.ne_zero).mp hpr
      exact hpi.isMaximal hpr.ne_zero
  have h1 := ideal_product_index_bound (M := M) S hS (summand_weight K m)
  have h2 := theorem_index_bound_with_prime_set (M := M) m hm T (fun p h => ⟨(hT p h).1, (hT p h).2⟩) hM
  have h3 : W.relIndex (W ⊔ E) * (W ⊔ E).index = W.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h4 : W.relIndex (W ⊔ E) = W.relIndex E := Subgroup.relIndex_sup_left E W
  rw [h4] at h3
  calc (∏ p ∈ S, congruence_norm_index K M p (summand_weight K m p)) * 2 ^ (complex_places_filter K M).card ≤ W.index := h1
    _ = W.relIndex E * (W ⊔ E).index := h3.symm
    _ ≤ W.relIndex E * equiv_class_count K M m := Nat.mul_le_mul_left _ h2
    _ = equiv_class_count K M m * W.relIndex E := Nat.mul_comm _ _

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
