import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma unit_ratio_in_local_component (q : Ideal (𝓞 K)) (hq : q.IsPrime) (I J J' : Ideal (𝓞 K))
    (a b a' b' : 𝓞 K) (u u' : Kˣ) (hI : I ≠ ⊥) (ha : a ≠ 0) (ha' : a' ≠ 0) (h_mem_10 : ¬ J ≤ q)
    (h_not_le_3 : ¬ J' ≤ q) (h1 : Ideal.span {a} * I = Ideal.span {b} * J)
    (h2 : Ideal.span {a'} * I = Ideal.span {b'} * J') (hu : (u : K) * (a : K) = (b : K))
    (hu' : (u' : K) * (a' : K) = (b' : K)) :
    u⁻¹ * u' ∈ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K q 0 := by
  obtain ⟨j, witness_exists, h_j_in_q⟩ := SetLike.not_le_iff_exists.mp h_mem_10
  obtain ⟨j', h_mem_span_mul, exists_not_le_x⟩ := SetLike.not_le_iff_exists.mp h_not_le_3
  have hb : b ≠ 0 := by
    rintro rfl
    have : Ideal.span {a} * I = ⊥ := by rw [h1, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have hb' : b' ≠ 0 := by
    rintro rfl
    have : Ideal.span {a'} * I = ⊥ := by rw [h2, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha' (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have m1 : b * j ∈ Ideal.span {a} * I := by
    rw [h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) witness_exists
  obtain ⟨i, h_upper_bound_16, hi⟩ := Ideal.mem_span_singleton_mul.mp m1
  have double_poly_map : a' * i ∈ Ideal.span {b'} * J' := by
    rw [← h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a') h_upper_bound_16
  obtain ⟨c, -, hc⟩ := Ideal.mem_span_singleton_mul.mp double_poly_map
  have implication_chain_3 : b' * j' ∈ Ideal.span {a'} * I := by
    rw [h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b') h_mem_span_mul
  obtain ⟨i', h_i_not_in_range, hi'⟩ := Ideal.mem_span_singleton_mul.mp implication_chain_3
  have galois_division_valuation : a * i' ∈ Ideal.span {b} * J := by
    rw [← h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) h_i_not_in_range
  obtain ⟨d, -, hd⟩ := Ideal.mem_span_singleton_mul.mp galois_division_valuation
  have e1 : b * a' * j = a * b' * c := by
    calc b * a' * j = a' * (b * j) := by ring
      _ = a' * (a * i) := by rw [hi]
      _ = a * (a' * i) := by ring
      _ = a * b' * c := by rw [← hc]; ring
  have e2 : a * b' * j' = b * a' * d := by
    calc a * b' * j' = a * (b' * j') := by ring
      _ = a * (a' * i') := by rw [hi']
      _ = a' * (a * i') := by ring
      _ = b * a' * d := by rw [← hd]; ring
  have kernel_nonzero_2 : a * b * a' * b' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) ha') hb'
  have eval_rename_sum_inr_eq_aeval_map : j * j' = c * d := by
    apply mul_left_cancel₀ kernel_nonzero_2
    calc a * b * a' * b' * (j * j') = (b * a' * j) * (a * b' * j') := by ring
      _ = (a * b' * c) * (b * a' * d) := by rw [e1, e2]
      _ = a * b * a' * b' * (c * d) := by ring
  have h_q_in_omega_set : d ∉ q := by
    intro h_q_in_omega_set
    have : j * j' ∈ q := by rw [eval_rename_sum_inr_eq_aeval_map]; exact Ideal.mul_mem_left q c h_q_in_omega_set
    rcases hq.mem_or_mem this with h | h
    · exact h_j_in_q h
    · exact exists_not_le_x h
  have hK : ((a : K) * b' * j') = (b : K) * a' * d := by
    have := congrArg (algebraMap (𝓞 K) K) e2
    simpa only [map_mul] using this
  have ha0 : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have a_ne_zero : (a' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha'
  have key : (u' : K) * j' = (u : K) * d := by
    apply mul_left_cancel₀ (mul_ne_zero ha0 a_ne_zero)
    calc (a : K) * a' * ((u' : K) * j') = a * ((u' : K) * a') * j' := by ring
      _ = a * b' * j' := by rw [hu']
      _ = b * a' * d := hK
      _ = a * a' * ((u : K) * d) := by rw [← hu]; ring
  apply Subgroup.subset_closure
  refine ⟨d, j', h_q_in_omega_set, exists_not_le_x, ?_, by simp⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, key, ← mul_assoc,
    inv_mul_cancel₀ u.ne_zero, one_mul]

theorem multiplicative_map_on_ideals (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : artin_l_frobenius.congruence_subgroups_units.ideal_divisibility_property K (· ∈ S)) :
    ∃ ρ : Ideal (𝓞 K) → Kˣ ⧸ combined_subgroup K n S k, consistent_quotient_map K n S k ρ ∧
      ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → ρ (I * J) = ρ I * ρ J := by
  classical
  have witt_unit_decomposition_bundle_witt_vector_teichmuller_main_properties : ∀ (a b : 𝓞 K), a ≠ 0 → b ≠ 0 → ∃ u : Kˣ, (u : K) * (a : K) = (b : K) := by
    intro a b ha hb
    refine ⟨Units.mk0 ((b : K) / a) (div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hb)
      (RingOfIntegers.coe_ne_zero_iff.mpr ha)), ?_⟩
    rw [Units.val_mk0, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr ha)]
  have rep : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ (J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), J ≠ ⊥ ∧
      a ≠ 0 ∧ maximal_ideals_covered K S J ∧ Ideal.span {a} * I = Ideal.span {b} * J ∧
      (u : K) * (a : K) = (b : K) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, left_kernel_of_one_minus_eps, h_deformation, hsupp⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat I hI
    obtain ⟨u, hu⟩ := witt_unit_decomposition_bundle_witt_vector_teichmuller_main_properties a b ha hb
    exact ⟨J, a, b, u, left_kernel_of_one_minus_eps, ha, hsupp, h_deformation, hu⟩
  let ρ : Ideal (𝓞 K) → Kˣ ⧸ combined_subgroup K n S k := fun I =>
    if h : I ≠ ⊥ then QuotientGroup.mk (s := combined_subgroup K n S k) (Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rep I h))))) else 1
  have h_preservation_2 : consistent_quotient_map K n S k ρ := by
    intro I J a b u hI left_kernel_of_one_minus_eps ha hsupp h_deformation hu
    simp only [ρ, ne_eq, hI, not_false_eq_true, dite_true]
    obtain ⟨-, ha₀, h_choose_spec, h_extra_bound_8, h_u0_le_u⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep I hI))))
    rw [QuotientGroup.eq]
    apply le_sup_right (a := nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k)
    rw [artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨hq_max, q_in_set⟩
    exact unit_ratio_in_local_component q hq_max.isPrime I _ J _ _ a b _ u hI ha₀ ha
      (fun h => q_in_set (h_choose_spec q hq_max h)) (fun h => q_in_set (hsupp q hq_max h)) h_extra_bound_8 h_deformation h_u0_le_u hu
  refine ⟨ρ, h_preservation_2, ?_⟩
  intro I J hI left_kernel_of_one_minus_eps
  obtain ⟨J₁, a, b, u, hJ₁, ha, hs₁, h_maximizer, hu⟩ := rep I hI
  obtain ⟨J₂, a', b', u', h_compat_4, ha', hs₂, has_rational_expansion_2, hu'⟩ := rep J left_kernel_of_one_minus_eps
  have hIJ : I * J ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hI h
    · exact left_kernel_of_one_minus_eps h
  have h_period_domain_exists : J₁ * J₂ ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hJ₁ h
    · exact h_compat_4 h
  have hsupp : maximal_ideals_covered K S (J₁ * J₂) := by
    intro Q hQ hle
    rcases hQ.isPrime.mul_le.mp hle with h | h
    · exact hs₁ Q hQ h
    · exact hs₂ Q hQ h
  have h_deformation : Ideal.span {a * a'} * (I * J) = Ideal.span {b * b'} * (J₁ * J₂) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {a} * Ideal.span {a'} * (I * J)
        = (Ideal.span {a} * I) * (Ideal.span {a'} * J) := by ring
      _ = (Ideal.span {b} * J₁) * (Ideal.span {b'} * J₂) := by rw [h_maximizer, has_rational_expansion_2]
      _ = Ideal.span {b} * Ideal.span {b'} * (J₁ * J₂) := by ring
  have h_u_le_pow13 : ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((b * b' : 𝓞 K) : K) := by
    calc ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((u : K) * a) * ((u' : K) * a') := by
          push_cast; ring
      _ = ((b * b' : 𝓞 K) : K) := by rw [hu, hu']; push_cast; ring
  rw [h_preservation_2 (I * J) (J₁ * J₂) (a * a') (b * b') (u * u') hIJ h_period_domain_exists (mul_ne_zero ha ha') hsupp h_deformation
    h_u_le_pow13, h_preservation_2 I J₁ a b u hI hJ₁ ha hs₁ h_maximizer hu, h_preservation_2 J J₂ a' b' u' left_kernel_of_one_minus_eps h_compat_4 ha' hs₂ has_rational_expansion_2 hu',
    QuotientGroup.mk_mul]

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
