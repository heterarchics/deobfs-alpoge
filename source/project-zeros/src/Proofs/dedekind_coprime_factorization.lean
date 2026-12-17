import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.ramification_ideal_bounds

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem dedekind_coprime_factorization {R : Type*} [CommRing R] [IsDedekindDomain R] (N I : Ideal R)
    (hI : I ≠ ⊥) (valuation_bound_submodule_2 : N ≠ ⊥) : ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * I = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
  by_cases hN : N = ⊤
  · exact ⟨I, 1, 1, one_ne_zero, one_ne_zero, hI, rfl, by rw [hN, sup_top_eq]⟩
  obtain ⟨b, h_b_in_ideal, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J', hJ'⟩ : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr h_b_in_ideal)
  have h_j_ne_zero : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact hb hJ'
  have h1 : J' ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hN1 : N ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hL : J' * N ≠ 0 := mul_ne_zero h1 hN1
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J' * N ≤ J') hL
  have h_ht_bound : c ∈ J' := hc ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : J' ∣ Ideal.span {c} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h_ht_bound)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 : J' * N = J' * 1 := by
      rw [mul_one]
      simpa using hc
    exact hN (by simpa using mul_left_cancel₀ h1 h2)
  refine ⟨J, c, b, hc0, hb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at left_kernel_of_one_minus_eps
    exact hc0 left_kernel_of_one_minus_eps
  · rw [left_kernel_of_one_minus_eps, hJ']
    ring
  · by_contra H
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ H
    have h3 : J' ≤ J' * P := by
      calc J' = J' * N ⊔ Ideal.span {c} := hc.symm
        _ ≤ J' * P := by
          refine sup_le (Ideal.mul_mono_right (le_trans le_sup_right hJP)) ?_
          rw [left_kernel_of_one_minus_eps]
          exact Ideal.mul_mono_right (le_trans le_sup_left hJP)
    obtain ⟨K0, hK0⟩ := Ideal.dvd_iff_le.mpr h3
    have h4 : J' * 1 = J' * (P * K0) := by
      rw [mul_one, ← mul_assoc]
      exact hK0
    have h5 := mul_left_cancel₀ h1 h4
    apply hP.ne_top
    rw [eq_top_iff, ← Ideal.one_eq_top, h5]
    exact Ideal.mul_le_left

private theorem finite_coprime_reps_dedekind {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype (ClassGroup R)] (N : Ideal R) (valuation_bound_submodule_2 : N ≠ ⊥) :
    ∃ S : Finset (Ideal R), (∀ J ∈ S, J ≠ ⊥ ∧ J ⊔ N = ⊤) ∧ ∀ I : Ideal R, I ≠ ⊥ →
      ∃ J ∈ S, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  classical
  have hr : ∀ c : ClassGroup R, ∃ combined_index_type_admissible_pair_data_bundle : (Ideal R)⁰, ClassGroup.mk0 combined_index_type_admissible_pair_data_bundle = c :=
    fun c => ClassGroup.mk0_surjective c
  choose combined_index_type_admissible_pair_data_bundle hI0 using hr
  have hk : ∀ c : ClassGroup R, ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * (combined_index_type_admissible_pair_data_bundle c : Ideal R) = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
    intro c
    refine dedekind_coprime_factorization N _ ?_ valuation_bound_submodule_2
    have := nonZeroDivisors.coe_ne_zero (combined_index_type_admissible_pair_data_bundle c)
    rwa [Ideal.zero_eq_bot] at this
  choose J a b ha hb left_kernel_of_one_minus_eps he hcop using hk
  refine ⟨Finset.univ.image J, ?_, ?_⟩
  · intro analytic_function_properties h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨left_kernel_of_one_minus_eps c, hcop c⟩
  · intro I hI
    have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mp (hI0 (ClassGroup.mk0 ⟨I, hI'⟩)).symm
    refine ⟨J (ClassGroup.mk0 ⟨I, hI'⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      a (ClassGroup.mk0 ⟨I, hI'⟩) * x, y * b (ClassGroup.mk0 ⟨I, hI'⟩),
      mul_ne_zero (ha _) hx, mul_ne_zero hy (hb _), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc, hxy, mul_assoc, ← he]
    ring

theorem exists_maximal_ideal_finset_number_field (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ T : Finset (Ideal (𝓞 K)),
    (∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p ∧ ¬ has_ramification_above K M p) ∧
    ideal_divisibility_property M (fun Q => Q.under (𝓞 K) ∈ T) ∧ ideal_divisibility_property K (· ∈ T) := by
  classical
  obtain ⟨pair_relation_def, r_nonneg⟩ := ramified_primes_finset (K := K) (M := M)
  have pair_ne_bot : ∀ p ∈ pair_relation_def, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((r_nonneg p).mp hp).1 (NumberField.RingOfIntegers.not_isField K)
  set noetherian_operators_existence : Ideal (𝓞 K) := m * ∏ p ∈ pair_relation_def, p with noetherian_factorization
  have noetherian_ne_bot : noetherian_operators_existence ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, noetherian_factorization]
    refine mul_ne_zero (by rwa [Ideal.zero_eq_bot]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact pair_ne_bot p hp
  set restricted_triple_subtype : Ideal (𝓞 M) := noetherian_operators_existence.map (algebraMap (𝓞 K) (𝓞 M)) with hNM
  have h_unique_pair : restricted_triple_subtype ≠ ⊥ := by
    rw [hNM, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact noetherian_ne_bot
  obtain ⟨to_finset, coprime_solution_mod, h_sol_mod_pn⟩ := finite_coprime_reps_dedekind noetherian_operators_existence noetherian_ne_bot
  obtain ⟨bounded_subspace_existence, coprime_sol, h_solution_coprime⟩ := finite_coprime_reps_dedekind restricted_triple_subtype h_unique_pair
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ noetherian_operators_existence ≤ p → ¬ m ≤ p ∧ ¬ has_ramification_above K M p :=
    fun p hp h => ⟨fun hm => h (le_trans Ideal.mul_le_left hm), fun hr => h (le_trans
      Ideal.mul_le_right (Ideal.dvd_iff_le.mp
        (Finset.dvd_prod_of_mem (fun q => q) ((r_nonneg p).mpr ⟨hp, hr⟩))))⟩
  refine ⟨to_finset.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset) ∪
    bounded_subspace_existence.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset.image
      (fun Q => Q.under (𝓞 K))), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨J, left_kernel_of_one_minus_eps, h_hp_exists⟩ := Finset.mem_biUnion.mp h
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (coprime_solution_mod J left_kernel_of_one_minus_eps).1] at h_hp_exists
      have hp0 : p ≠ ⊥ := fun h0 => (coprime_solution_mod J left_kernel_of_one_minus_eps).1 (eq_bot_iff.mpr (h0 ▸ h_hp_exists.2))
      have hmax : p.IsMaximal := h_hp_exists.1.isMaximal hp0
      refine ⟨hmax, key p hmax fun hN => hmax.ne_top ?_⟩
      rw [eq_top_iff, ← (coprime_solution_mod J left_kernel_of_one_minus_eps).2]
      exact sup_le h_hp_exists.2 hN
    · obtain ⟨J, left_kernel_of_one_minus_eps, h_hp_exists⟩ := Finset.mem_biUnion.mp h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp h_hp_exists
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (coprime_sol J left_kernel_of_one_minus_eps).1] at hQ
      have h_log_height_nonneg_2 : Q ≠ ⊥ := fun h0 => (coprime_sol J left_kernel_of_one_minus_eps).1 (eq_bot_iff.mpr (h0 ▸ hQ.2))
      have h_q_maximal : Q.IsMaximal := hQ.1.isMaximal h_log_height_nonneg_2
      have hmax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
      refine ⟨hmax, key _ hmax fun hN => h_q_maximal.ne_top ?_⟩
      rw [eq_top_iff, ← (coprime_sol J left_kernel_of_one_minus_eps).2]
      refine sup_le hQ.2 ?_
      rw [hNM, Ideal.map_le_iff_le_comap]
      exact hN
  · intro I hI
    obtain ⟨J, left_kernel_of_one_minus_eps, a, b, ha, hb, he⟩ := h_solution_coprime I hI
    refine ⟨J, a, b, ha, hb, (coprime_sol J left_kernel_of_one_minus_eps).1, he, fun Q hQ hbound_3 => ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, left_kernel_of_one_minus_eps, Finset.mem_image.mpr ⟨Q, ?_, rfl⟩⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (coprime_sol J left_kernel_of_one_minus_eps).1]
    exact ⟨hQ.isPrime, hbound_3⟩
  · intro I hI
    obtain ⟨J, left_kernel_of_one_minus_eps, a, b, ha, hb, he⟩ := h_sol_mod_pn I hI
    refine ⟨J, a, b, ha, hb, (coprime_solution_mod J left_kernel_of_one_minus_eps).1, he, fun Q hQ hbound_3 => ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, left_kernel_of_one_minus_eps, ?_⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (coprime_solution_mod J left_kernel_of_one_minus_eps).1]
    exact ⟨hQ.isPrime, hbound_3⟩

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
