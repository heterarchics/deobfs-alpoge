import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.maximal_ideal_index_bound
import Proofs.galois_relative_index_bound
import Proofs.cyclic_galois_finrank
import Proofs.dedekind_coprime_factorization
import Proofs.ramification_ideal_bounds

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

private lemma maximal_ideal_nonzero (K : Type) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)

private lemma box_invariance_under_linear_shift (K : Type) [Field K] [NumberField K] (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hp : p.IsMaximal) (k : ℕ) (hle : m ≤ p ^ k) : k ≤ congruence_subgroups_units.summand_weight K m p := by
  have hp0 : p ≠ ⊥ := maximal_ideal_nonzero K p hp
  have hprime : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
  have hdvd : p ^ k ∣ m := Ideal.dvd_iff_le.mpr hle
  have hle' : UniqueFactorizationMonoid.normalizedFactors (p ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors m :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp0) hm).mp hdvd
  have h_factorization_13 := Multiset.count_le_of_le p hle'
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at h_factorization_13
  exact h_factorization_13

theorem conductor_degree_bound_base_case : conductor_degree_bound_exists := by
  intro K M _ _ _ _ _ _ hcyc
  classical
  obtain ⟨R, hR⟩ := congruence_subgroups_units.ramified_primes_finset (K := K) (M := M)
  have h_nonneg_expression : ∀ p ∈ R, ∃ κ : ℕ, ∀ k, κ ≤ k →
      Module.finrank K M / congruence_subgroups_units.fiber_cardinality_over_ideal K M p ≤ congruence_subgroups_units.congruence_norm_index K M p k :=
    fun p hp => (congruence_subgroups_units.cyclic_galois_finrank_inequality hcyc p ((hR p).1 hp).1).1
  choose! κ hκ using h_nonneg_expression
  set κ' : Ideal (𝓞 K) → ℕ := fun p => max (κ p) 1 with hκ'
  set m₀ : Ideal (𝓞 K) := ∏ p ∈ R, p ^ κ' p with hm₀
  have h_m_ne_bot : m₀ ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hm₀, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact maximal_ideal_nonzero K p ((hR p).1 hp).1)
  have maximal_ideal_ramification_iff : ∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ has_ramification_above K M p) := by
    intro p hp
    constructor
    · intro hle
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hp.isPrime).mp hle
      have hqp' : q ≤ p := Ideal.IsPrime.le_of_pow_le (hP := hp.isPrime) hqp
      have hq_max : q.IsMaximal := ((hR q).1 hq).1
      have : q = p := hq_max.eq_of_le hp.ne_top hqp'
      subst this
      exact ((hR q).1 hq).2
    · intro h_diff_det_hyp
      have h_has_fderiv_5 : p ∈ R := (hR p).2 ⟨hp, h_diff_det_hyp⟩
      calc m₀ ≤ p ^ κ' p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_has_fderiv_5)
        _ ≤ p := Ideal.pow_le_self (by simp [hκ'])
  refine ⟨m₀, h_m_ne_bot, maximal_ideal_ramification_iff, fun m hm hle => ?_⟩
  obtain ⟨T, hT, taylor_map_witness, h_taylor_map⟩ := congruence_subgroups_units.exists_maximal_ideal_finset_number_field (M := M) m hm
  set S := T ∪ congruence_subgroups_units.support_function_set K m with h_s_def_3
  have h_diff_det_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K M p → m ≤ p :=
    fun p hp hr => hle.trans ((maximal_ideal_ramification_iff p hp).2 hr)
  have G := congruence_subgroups_units.product_index_bound m hm T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) h_diff_det_hyp taylor_map_witness
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hmem
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero
      exact Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hp0
  have k_subset_s : congruence_subgroups_units.ideal_divisibility_property K (· ∈ S) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, left_kernel_of_one_minus_eps, heq, hsupp⟩ := h_taylor_map I hI
    exact ⟨J, a, b, ha, hb, left_kernel_of_one_minus_eps, heq, fun Q hQ hbound_3 => Finset.mem_union_left _ (hsupp Q hQ hbound_3)⟩
  have ramified_maximal_in_set : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K M p → p ∈ S := by
    intro p hp hr
    apply Finset.mem_union_right
    have h1 : 1 ≤ congruence_subgroups_units.summand_weight K m p := box_invariance_under_linear_shift K m p hm hp 1 (by rw [pow_one]; exact h_diff_det_hyp p hp hr)
    unfold congruence_subgroups_units.support_function_set
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp h1
  have U := congruence_subgroups_units.finrank_rel_index_bound hcyc S hS k_subset_s ramified_maximal_in_set (congruence_subgroups_units.summand_weight K m)
  set n := Module.finrank K M with hn
  set Λ := ∏ p ∈ S, congruence_subgroups_units.congruence_norm_index K M p (congruence_subgroups_units.summand_weight K m p) with hΛ
  set X := ∏ p ∈ S, n / congruence_subgroups_units.fiber_cardinality_over_ideal K M p with hX
  set I := (congruence_subgroups_units.restricted_congruence_subgroup K M S (congruence_subgroups_units.summand_weight K m)).relIndex (congruence_subgroups_units.comaximal_congruence_subgroup K S) with hI
  set h := equiv_class_count K M m with hh
  set r := (complex_places_filter K M).card with hr
  have card_prod_le_nb : X ≤ Λ := by
    apply Finset.prod_le_prod
    intro p hp
    by_cases hpr : has_ramification_above K M p
    · have h_has_fderiv_5 : p ∈ R := (hR p).2 ⟨hS p hp, hpr⟩
      apply hκ p h_has_fderiv_5
      have h1 : κ p ≤ κ' p := le_max_left _ _
      have h2 : κ' p ≤ congruence_subgroups_units.summand_weight K m p := by
        apply box_invariance_under_linear_shift K m p hm (hS p hp)
        exact hle.trans (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_has_fderiv_5))
      exact h1.trans h2
    · exact (congruence_subgroups_units.cyclic_galois_finrank_inequality hcyc p (hS p hp)).2 hpr _
  have h_pos_x : 0 < X := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h1, h2⟩ := congruence_subgroups_units.ramification_index_bounds (M := M) p (hS p hp)
    exact Nat.div_pos h2 h1
  have radius_bound_3 : 0 < 2 ^ r := pow_pos (by norm_num) _
  have abs_norm_pos : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h0 | h0
    · exfalso
      rw [h0, mul_zero] at G
      have : 0 < Λ * 2 ^ r := Nat.mul_pos (lt_of_lt_of_le h_pos_x card_prod_le_nb) radius_bound_3
      omega
    · exact h0
  have key : n * I ≤ h * I :=
    calc n * I ≤ X * 2 ^ r := U
      _ ≤ Λ * 2 ^ r := Nat.mul_le_mul_right _ card_prod_le_nb
      _ ≤ h * I := G
  exact Nat.le_of_mul_le_mul_right key abs_norm_pos

end artin_l_frobenius

end invariant_function_structure
