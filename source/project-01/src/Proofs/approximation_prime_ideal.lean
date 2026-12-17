module
public import Proofs.different_ramification_bound

public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField

private theorem approximation_at_prime_ideal {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) (m : ℕ)
    (I : Ideal (𝓞 L)) (hIP : ¬ I ≤ P) :
    ∃ s ∈ I, s - 1 ∈ P ^ m ∧ ∀ Q : Ideal (𝓞 L), Q.IsPrime →
      Q.under (𝓞 F) = P.under (𝓞 F) → Q ≠ P → s ∈ Q ^ m := by
  have hw0 : P.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have : (P.under (𝓞 F)).IsMaximal :=
    Ideal.IsPrime.isMaximal (Ideal.IsPrime.under (𝓞 F) P) hw0
  have prime_annihilator_max : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  obtain ⟨T, h_primes_iff⟩ : ∃ T : Finset (Ideal (𝓞 L)),
      ∀ Q, Q ∈ T ↔ Q ∈ Ideal.primesOver (P.under (𝓞 F)) (𝓞 L) ∧ Q ≠ P :=
    ⟨(IsDedekindDomain.primesOver_finite (P.under (𝓞 F)) (𝓞 L)).toFinset.erase P,
      fun Q => by rw [Finset.mem_erase, Set.Finite.mem_toFinset, and_comm]⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal (𝓞 L), K = ∏ Q ∈ T, Q ^ m := ⟨_, rfl⟩
  have hJP : ¬ I * K ≤ P := by
    rw [Ideal.IsPrime.mul_le inferInstance]
    rintro (h | h)
    · exact hIP h
    · rw [hK] at h
      obtain ⟨Q, pair_second_component, hQP⟩ := (Ideal.IsPrime.prod_le inferInstance).mp h
      obtain ⟨hQ, h_q_ne_bot⟩ := (h_primes_iff Q).mp pair_second_component
      have : Q.IsPrime := hQ.1
      have h_log_height_nonneg_2 : Q ≠ ⊥ := by
        rintro rfl
        exact hw0 (hQ.2.over.trans (Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))))
      have h_q_maximal_2 : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ.1 h_log_height_nonneg_2
      exact h_q_ne_bot (h_q_maximal_2.eq_of_le prime_annihilator_max.ne_top (Ideal.IsPrime.le_of_pow_le hQP))
  have hsup : P ^ m ⊔ I * K = ⊤ := by
    have h1 : P ⊔ I * K = ⊤ := by
      by_contra h
      exact hJP (le_sup_right.trans (prime_annihilator_max.eq_of_le h le_sup_left).symm.le)
    simpa using Ideal.pow_sup_pow_eq_top (m := m) (n := 1) h1
  have one_in_ideal : (1 : 𝓞 L) ∈ P ^ m ⊔ I * K := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp one_in_ideal
  have hzI : z ∈ I := Ideal.mul_le_left (I := I) (J := K) hz
  refine ⟨z, hzI, ?_, ?_⟩
  · have coordinate_satisfies_H : z - 1 = -y := by rw [← hyz]; ring
    rw [coordinate_satisfies_H]
    exact neg_mem hy
  · intro Q hQ h_lies_over hQP
    have pair_second_component : Q ∈ T := (h_primes_iff Q).mpr ⟨⟨hQ, ⟨h_lies_over.symm⟩⟩, hQP⟩
    rw [hK] at hz
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ pair_second_component)
      (Ideal.mul_le_right (I := I) (J := ∏ Q ∈ T, Q ^ m) hz)

theorem different_bound_from_trace_ramification : different_bound_from_lemmas := by
  intro h_intro_12 h_intro_16 h_intro_20 h_degree_bound F L _ _ _ _ _ _ P _ hP j m hn hm hm1 hD
  obtain ⟨a, ha0, haw, I, hIP, h_deformation⟩ := h_degree_bound F L P hP j m hm hm1
  obtain ⟨s, h_sym_in_implies, hs1, h_s_q_le_eta⟩ := approximation_at_prime_ideal (F := F) P hP m I hIP
  obtain ⟨c, t, hc, ht, htc⟩ := h_intro_12 F L P m s hs1 h_s_q_le_eta
  have t_in_ideal : t - (c : 𝓞 F) ∈ P.under (𝓞 F) ^ j := by
    apply h_intro_20 F L P hP j m hm hm1
    rw [Ideal.mem_comap, map_sub, map_natCast]
    exact htc
  have h_aeval_eq_submodule : (c : 𝓞 F) ∉ P.under (𝓞 F) ^ j := by
    intro h
    obtain ⟨k, hk⟩ := hc
    apply hn
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  obtain ⟨u, hu⟩ := h_intro_16 F L (P ^ m) a s ha0 hD (fun x hx => by
    rw [h_deformation, mul_comm s x]
    exact Ideal.mul_mem_mul hx h_sym_in_implies)
  have hut : a * u = t := RingOfIntegers.ext (hu.trans ht.symm)
  have h_const_apply : t ∈ P.under (𝓞 F) ^ j := hut ▸ Ideal.mul_mem_right _ _ haw
  exact h_aeval_eq_submodule (by simpa using sub_mem h_const_apply t_in_ideal)

end bounded_height_framework_2.gaussian_theta_transformations
