import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace valuation_subring_basic_properties

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (X.M + 1)}

theorem mem_R_iff_zero {O : ValuationSubring K} {q : PrimeSpectrum (X.local_deriv_bound b)}
    (hO : (O : Set K) = X.stalk_image_subring b q) (y : K) : y ∈ O ↔ y ∈ X.stalk_image_subring b q := by
  rw [← SetLike.mem_coe, hO]

theorem valuation_lt_one_on_ideal_valuation_subring_basic_properties {O : ValuationSubring K} {q : PrimeSpectrum (X.local_deriv_bound b)}
    (hO : (O : Set K) = X.stalk_image_subring b q) {s : X.local_deriv_bound b} (hs : s ∈ q.asIdeal)
    (h0 : (s : K) ≠ 0) : O.valuation (s : K) < 1 := by
  have h1 : O.valuation (s : K) ≤ 1 :=
    (O.valuation_le_one_iff _).2 ((mem_R_iff_zero hO _).2 (element_in_localization_at_prime q s.2))
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hinv : (s : K)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, heq, inv_one]
  obtain ⟨t, ht, hypotheses_imply_all_satisfying⟩ := (mem_R_iff_zero hO _).1 hinv
  have height_one_spectrum_of_maximal : t = ⟨_, hypotheses_imply_all_satisfying⟩ * s := Subtype.ext (by
    change (t : K) = (t : K) * (s : K)⁻¹ * (s : K)
    field_simp)
  exact ht (height_one_spectrum_of_maximal ▸ q.asIdeal.mul_mem_left _ hs)

theorem is_special_scaling {O : ValuationSubring K} {π : K} (hπ : uniformizer_with_discrete_value_group O π) {g : K} (hg : g ≠ 0)
    (integral_g_j : g ∈ O) : ∃ n : ℕ, O.valuation g = O.valuation π ^ n := by
  obtain ⟨j, hj⟩ := hπ.2 g hg
  have h_level_bound_2 : O.valuation π < 1 := hπ.1.uniformizer_valuation_lt_one
  have pi_ne_zero_2 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1.1
  have hg1 : O.valuation g ≤ 1 := (O.valuation_le_one_iff _).2 integral_g_j
  have hj0 : 0 ≤ j := by
    by_contra hneg
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -((m : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
    have : O.valuation g = (O.valuation π ^ (m + 1))⁻¹ := by
      rw [hj, hm, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have hlt : O.valuation π ^ (m + 1) < 1 := pow_lt_one' h_level_bound_2 (Nat.succ_ne_zero m)
    rw [this] at hg1
    have hmul := mul_le_mul' hg1 (le_refl (O.valuation π ^ (m + 1)))
    rw [inv_mul_cancel₀ (pow_ne_zero _ pi_ne_zero_2), one_mul] at hmul
    exact absurd hmul (not_le.2 hlt)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  exact ⟨n, by rw [hj, zpow_natCast]⟩

theorem prime_ideal_height_one_valuation_subring_basic_properties {O : ValuationSubring K} {π : K} {q : PrimeSpectrum (X.local_deriv_bound b)}
    (hπ : uniformizer_with_discrete_value_group O π) (hO : (O : Set K) = X.stalk_image_subring b q) (htop : O ≠ ⊤) :
    q.asIdeal.height = 1 := by
  have hbot : q.asIdeal ≠ ⊥ := by
    intro hq
    refine htop (top_unique fun y _ => ?_)
    obtain ⟨a, s, ha, hs, hs0, rfl⟩ := elements_are_fractions X b y
    refine (mem_R_iff_zero hO _).2 ⟨⟨s, hs⟩, fun h => hs0 ?_, ?_⟩
    · rw [hq, Ideal.mem_bot] at h
      exact congrArg Subtype.val h
    · change s * (a / s) ∈ X.local_deriv_bound b
      rwa [mul_div_cancel₀ _ hs0]
  have ideal_restriction_norm_bound : ∀ p : Ideal (X.local_deriv_bound b), p.IsPrime → p < q.asIdeal → p = ⊥ := by
    intro p hp hpq
    by_contra hp0
    obtain ⟨g, hgp, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    obtain ⟨s, hsq, homogeneous_submodule_as_span⟩ := SetLike.exists_of_lt hpq
    have gcd_ne_zero : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hs0 : (s : K) ≠ 0 := fun h => homogeneous_submodule_as_span ((Subtype.ext h : s = 0) ▸ p.zero_mem)
    have h_unit_valuation : O.valuation (s : K) ≤ O.valuation π := (hπ.1.2 _).1 (valuation_lt_one_on_ideal_valuation_subring_basic_properties hO hsq hs0)
    obtain ⟨n, hn⟩ := is_special_scaling hπ gcd_ne_zero ((mem_R_iff_zero hO _).2 (element_in_localization_at_prime q g.2))
    have hmem : (s : K) ^ n / g ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, hn,
        div_le_one₀ (zero_lt_iff.2 (by rw [← hn]; exact (Valuation.ne_zero_iff _).2 gcd_ne_zero))]
      exact pow_le_pow_left' h_unit_valuation n
    obtain ⟨t, ht, hypotheses_imply_all_satisfying⟩ := (mem_R_iff_zero hO _).1 hmem
    have height_one_spectrum_of_maximal : t * s ^ n = ⟨_, hypotheses_imply_all_satisfying⟩ * g := Subtype.ext (by
      change (t : K) * (s : K) ^ n = (t : K) * ((s : K) ^ n / g) * g
      field_simp)
    have opaque_X_property_from_group_data : t * s ^ n ∈ p := height_one_spectrum_of_maximal ▸ p.mul_mem_left _ hgp
    rcases hp.mem_or_mem opaque_X_property_from_group_data with h | h
    · exact ht (hpq.le h)
    · exact homogeneous_submodule_as_span (hp.mem_of_pow_mem n h)
  refine le_antisymm ?_ ?_
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
    intro p hp hpq
    rw [ideal_restriction_norm_bound p hp hpq, Ideal.height_bot]
    exact zero_lt_one
  · exact Order.one_le_iff_ne_zero.2 fun h => hbot (Ideal.height_eq_zero_iff_eq_bot.1 h)

end valuation_subring_basic_properties

theorem valuation_subring_basic_properties : implication_chain_coordinate_to_valuation_extension := by
  intro hSC h_divisor_exists_2 hD L K _ _ _ _ X n O hn hX hP
  obtain ⟨htop, b, q, hO⟩ := hP
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨htop, b, q, hO⟩
  obtain ⟨O', gauss_valuation_on_polynomials, h_comap_bound⟩ := h_divisor_exists_2 L K n (X.local_deriv_bound b) (hSC L K X n hn hX b) hn q
    (valuation_subring_basic_properties.prime_ideal_height_one_valuation_subring_basic_properties hπ hO htop)
  have q_exists : O' = O := SetLike.coe_injective (h_comap_bound.trans hO.symm)
  exact q_exists ▸ gauss_valuation_on_polynomials

end bounded_height_framework.height_valuation_transfer
