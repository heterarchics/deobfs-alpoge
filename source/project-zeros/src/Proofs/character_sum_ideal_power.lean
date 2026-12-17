import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_character_construction

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem nontrivial_character_not_vanishing_sign_maps_zeta_bounds (hm : m ≠ ⊥) [Finite (coprime_ideal_quotient_type K M m)] (χ : coprime_ideal_quotient_type K M m →* ℂˣ)
    (hχ : χ ≠ 1) : ¬ (def_char_from_hom hm χ).is_trivial := by
  intro hP
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hχ
  obtain ⟨I, hI, rfl⟩ := quotient_surjective_sign_maps_zeta_bounds x
  have h := hP I hI.1 hI.2
  change ideal_character_value χ I = 1 at h
  rw [ideal_character_value, dif_pos hI] at h
  apply hx
  rw [MonoidHom.one_apply]
  exact Units.val_eq_one.mp h

open scoped Classical in
theorem sum_characters_ideal_power (hm : m ≠ ⊥) [Finite (coprime_ideal_quotient_type K M m)] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (hk : 1 ≤ k) :
    ∑ᶠ χ : coprime_ideal_quotient_type K M m →* ℂˣ, (def_char_from_hom hm χ).toFun v.asIdeal ^ k =
      if IsCoprime v.asIdeal m ∧ equiv_ideal_relation K M m (v.asIdeal ^ k) ⊤ then
        (Nat.card (coprime_ideal_quotient_type K M m) : ℂ) else 0 := by
  have := coprime_ideal_quotient_cancel_mul K M m
  have house_pow_le_pow_house : ∀ (χ : coprime_ideal_quotient_type K M m →* ℂˣ) (n : ℕ),
      ideal_character_value χ (v.asIdeal ^ n) = ideal_character_value χ v.asIdeal ^ n := by
    intro χ n
    induction n with
    | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, ideal_char_at_top_equals_one]
    | succ n ih => rw [pow_succ, ideal_char_multiplicative, ih, pow_succ]
  by_cases hc : IsCoprime v.asIdeal m
  · have boolean_component_weight : v.asIdeal ≠ ⊥ := v.ne_bot
    have h_val_lt_one_4 : v.asIdeal ^ k ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot] at boolean_component_weight ⊢
      exact pow_ne_zero k boolean_component_weight
    have h : v.asIdeal ^ k ≠ ⊥ ∧ IsCoprime (v.asIdeal ^ k) m := ⟨h_val_lt_one_4, hc.pow_left⟩
    have hs : ∀ χ : coprime_ideal_quotient_type K M m →* ℂˣ,
        (def_char_from_hom hm χ).toFun v.asIdeal ^ k = (χ (mk_coprime_ideal_class h) : ℂ) := by
      intro χ
      change ideal_character_value χ v.asIdeal ^ k = _
      rw [← house_pow_le_pow_house, ideal_character_value, dif_pos h]
    rw [finsum_congr hs, sum_characters_orthogonality]
    have hiff : mk_coprime_ideal_class (M := M) h = 1 ↔ equiv_ideal_relation K M m (v.asIdeal ^ k) ⊤ := by
      rw [← mk_top_ideal_eq_one (M := M) (m := m), mk_eq_iff_congruent]
    by_cases hr : equiv_ideal_relation K M m (v.asIdeal ^ k) ⊤
    · rw [if_pos (hiff.mpr hr), if_pos ⟨hc, hr⟩]
    · rw [if_neg (fun e => hr (hiff.mp e)), if_neg (fun e => hr e.2)]
  · have h0 : ∀ χ : coprime_ideal_quotient_type K M m →* ℂˣ, (def_char_from_hom hm χ).toFun v.asIdeal ^ k = 0 := by
      intro χ
      change ideal_character_value χ v.asIdeal ^ k = 0
      rw [(ideal_char_zero_iff_not_coprime χ _ v.ne_bot).mpr hc, zero_pow (by omega)]
    rw [finsum_congr h0, finsum_zero, if_neg (fun e => hc e.1)]

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
