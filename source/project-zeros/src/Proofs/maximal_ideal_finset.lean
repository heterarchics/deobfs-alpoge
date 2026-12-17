import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.dedekind_coprime_factorization

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem exists_maximal_ideal_finset (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (n : ℕ) (hn : n ≠ 0) (T_ge_ten_pow_eight : Finset (Ideal (𝓞 K)))
    (valuation_subring_integral : ∀ q ∈ T_ge_ten_pow_eight, (n : 𝓞 K) ∉ q ∧ ¬ m ≤ q) :
    ∃ S : Finset (Ideal (𝓞 K)), (∀ p ∈ S, p.IsMaximal) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) ∧ (∀ q ∈ T_ge_ten_pow_eight, q ∉ S) ∧
      artin_l_frobenius.congruence_subgroups_units.ideal_divisibility_property K (· ∈ S) := by
  classical
  set m0 : Ideal (𝓞 K) := m * Ideal.span {(n : 𝓞 K)} with m0_def
  have h_deformation : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hm0 : m0 ≠ ⊥ := by
    rw [m0_def, Ne, Ideal.mul_eq_bot]
    push Not
    exact ⟨hm, h_deformation⟩
  set filter_ne_bot := T_ge_ten_pow_eight.filter (· ≠ ⊥) with h_def_8
  set m' : Ideal (𝓞 K) := m0 * ∏ q ∈ filter_ne_bot, q with def_m_eq
  have hm' : m' ≠ ⊥ := by
    have H_product_rule : (∏ q ∈ filter_ne_bot, q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact (Finset.mem_filter.mp hq).2
    exact mul_ne_zero (show m0 ≠ 0 from hm0) H_product_rule
  obtain ⟨T, hT, -, h_irred_component_closed⟩ := artin_l_frobenius.congruence_subgroups_units.exists_maximal_ideal_finset_number_field (M := K) m' hm'
  have h_q_ne_zero_2 : m0 ≠ 0 := hm0
  have hA : ∀ p : Ideal (𝓞 K), p.IsMaximal → m0 ≤ p →
      p ∈ UniqueFactorizationMonoid.normalizedFactors m0 := by
    intro p hp hle
    have hp0 : p ≠ ⊥ := by
      rintro rfl
      exact hm0 (le_bot_iff.mp hle)
    have hpr : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd h_q_ne_zero_2
      hpr.irreducible (Ideal.dvd_iff_le.mpr hle)
    rwa [associated_iff_eq.mp hpq]
  have hB : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors m0, q.IsMaximal ∧ m0 ≤ q := by
    intro q hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
    have zero_character_bounded_denominator : q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq
    refine ⟨(Ideal.isPrime_of_prime hqp).isMaximal zero_character_bounded_denominator, ?_⟩
    exact Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
  refine ⟨T ∪ (UniqueFactorizationMonoid.normalizedFactors m0).toFinset, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · exact (hB p (Multiset.mem_toFinset.mp h)).1
  · intro p hp hle
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (hA p hp (le_trans Ideal.mul_le_left hle)))
  · intro p hp hn'
    refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (hA p hp (le_trans Ideal.mul_le_right ?_)))
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hn'
  · intro q hq q_in_set
    rcases Finset.mem_union.mp q_in_set with h | h
    · have hmax := (hT q h).1
      have hnle := (hT q h).2.1
      have zero_character_bounded_denominator : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax
        (NumberField.RingOfIntegers.not_isField K)
      apply hnle
      refine le_trans Ideal.mul_le_right ?_
      apply Ideal.le_of_dvd
      have hmem : q ∈ filter_ne_bot := by
        rw [h_def_8, Finset.mem_filter]
        exact ⟨hq, zero_character_bounded_denominator⟩
      exact Finset.dvd_prod_of_mem (fun q => q) hmem
    · obtain ⟨hmax, hle⟩ := hB q (Multiset.mem_toFinset.mp h)
      rcases hmax.isPrime.mul_le.mp hle with h1 | h1
      · exact (valuation_subring_integral q hq).2 h1
      · apply (valuation_subring_integral q hq).1
        exact h1 (Ideal.subset_span (Set.mem_singleton _))
  · intro I hI
    obtain ⟨J, a, b, ha, hb, left_kernel_of_one_minus_eps, heq, hsupp⟩ := h_irred_component_closed I hI
    exact ⟨J, a, b, ha, hb, left_kernel_of_one_minus_eps, heq, fun Q hQ hbound_3 => Finset.mem_union_left _ (hsupp Q hQ hbound_3)⟩

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
