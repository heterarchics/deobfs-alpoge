import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace valuation_localization_correspondence

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (X.M + 1)}

theorem inverse_not_in_localization {q : PrimeSpectrum (X.local_deriv_bound b)} {g : X.local_deriv_bound b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : (g : K)⁻¹ ∉ X.stalk_image_subring b q := by
  rintro ⟨s, hs, h⟩
  apply hs
  have hs' : s = g * ⟨_, h⟩ := Subtype.ext (by push_cast; field_simp)
  rw [hs']
  exact q.asIdeal.mul_mem_right _ hg

theorem valuation_lt_one_for_ideal_element {O : ValuationSubring K} {q : PrimeSpectrum (X.local_deriv_bound b)}
    (hO : (O : Set K) = X.stalk_image_subring b q) {g : X.local_deriv_bound b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : O.valuation (g : K) < 1 := by
  by_contra hlt
  push Not at hlt
  apply inverse_not_in_localization hg0 hg
  rw [← hO, SetLike.mem_coe]
  exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hlt)

theorem valuation_of_unit_eq_one {O : ValuationSubring K} {q : PrimeSpectrum (X.local_deriv_bound b)}
    (hO : (O : Set K) = X.stalk_image_subring b q) {s : X.local_deriv_bound b} (hs : s ∉ q.asIdeal) :
    O.valuation (s : K) = 1 := by
  have h1 : (s : K) ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact element_in_localization_at_prime q s.2
  have h2 : (s : K)⁻¹ ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact inverse_outside_prime_in_localization hs
  have h_coeff_eq_15 := (O.valuation_le_one_iff _).2 h1
  have h2' := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation (s : K) * O.valuation (s : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (not_in_span_implies_nonzero hs), map_one]
  refine le_antisymm h_coeff_eq_15 ?_
  calc (1 : _) = O.valuation (s : K) * O.valuation (s : K)⁻¹ := hm.symm
    _ ≤ O.valuation (s : K) * 1 := mul_le_mul_right h2' _
    _ = O.valuation (s : K) := mul_one _

theorem ideal_span_is_minimal_prime {O : ValuationSubring K} {q : PrimeSpectrum (X.local_deriv_bound b)}
    (hO : (O : Set K) = X.stalk_image_subring b q) {π : K} (hπ : uniformizer_with_discrete_value_group O π) {g : X.local_deriv_bound b}
    (hg0 : (g : K) ≠ 0) (hg : g ∈ q.asIdeal) : (Ideal.span {g}).IsMinimalPrime q.asIdeal := by
  refine ⟨⟨q.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hg⟩, fun p hp hpq => ?_⟩
  let P : PrimeSpectrum (X.local_deriv_bound b) := ⟨p, hp.1⟩
  have h_pow_bound_3 : P ≤ q := hpq
  have integer_primitive : g ∈ P.asIdeal := hp.2 (Ideal.mem_span_singleton_self g)
  intro c hc
  by_contra hcp
  have hc0 : (c : K) ≠ 0 := not_in_span_implies_nonzero (q := P) hcp
  have hvc : O.valuation (c : K) < 1 := valuation_lt_one_for_ideal_element hO hc0 hc
  obtain ⟨j, hj⟩ := hπ.2 g hg0
  have rho_pow_n_eq_pi : O.valuation (c : K) ≤ O.valuation π := (hπ.1.2 c).1 hvc
  have h_level_bound_2 : O.valuation π ≤ 1 := hπ.1.uniformizer_valuation_lt_one.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, O.valuation (c : K) ^ N ≤ O.valuation (g : K) := by
    rcases Int.eq_nat_or_neg j with ⟨N, rfl | rfl⟩
    · exact ⟨N, by rw [hj, zpow_natCast]; exact pow_le_pow_left₀ zero_le rho_pow_n_eq_pi N⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, hj, zpow_neg, zpow_natCast]
      have hpos : 0 < O.valuation π ^ N :=
        pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ.1.1)) N
      exact (one_le_inv₀ hpos).2 (pow_le_one₀ zero_le h_level_bound_2)
  have hg1 : 0 < O.valuation (g : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
  have hw : (c : K) ^ N / g ∈ O :=
    (O.valuation_le_one_iff _).1 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN hg1.le)
  have h1 : (c : K)⁻¹ ∈ X.stalk_image_subring b P := inverse_outside_prime_in_localization hcp
  have h2 : (c : K) ^ N / g ∈ X.stalk_image_subring b P := by
    apply localization_antitone_in_prime h_pow_bound_3
    rw [← hO]; exact hw
  have he : (g : K)⁻¹ = (c : K)⁻¹ ^ N * ((c : K) ^ N / g) := by
    rw [inv_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero N hc0), one_div]
  exact inverse_not_in_localization (q := P) hg0 integer_primitive (he ▸ (center_subring P).mul_mem ((center_subring P).pow_mem h1 N) h2)

theorem finite_weight_bounded_set (hD : dvr_residue_field_finite) (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) {g h : K}
    (hg : g ∈ X.local_deriv_bound b) (hh : h ∈ X.local_deriv_bound b) (hg0 : g ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    {O : ValuationSubring K | O ≠ ⊤ ∧ ∃ q : PrimeSpectrum (X.local_deriv_bound b),
      (O : Set K) = X.stalk_image_subring b q ∧ (O.valuation g ≠ 1 ∨ O.valuation h ≠ 1)}.Finite := by
  have : IsNoetherianRing (X.local_deriv_bound b) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  let F : Set (Ideal (X.local_deriv_bound b)) :=
    (Ideal.span {(⟨g, hg⟩ : X.local_deriv_bound b)}).minimalPrimes ∪
      (Ideal.span {(⟨h, hh⟩ : X.local_deriv_bound b)}).minimalPrimes
  have hF : F.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).union
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  let f : Ideal (X.local_deriv_bound b) → Set K :=
    fun I => {y | ∃ s : X.local_deriv_bound b, s ∉ I ∧ (s : K) * y ∈ X.local_deriv_bound b}
  refine ((hF.image f).preimage SetLike.coe_injective.injOn).subset ?_
  rintro O ⟨h_cover_11, q, hO, frame_derivative_formula⟩
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨h_cover_11, b, q, hO⟩
  refine ⟨q.asIdeal, ?_, hO.symm⟩
  by_cases hgq : (⟨g, hg⟩ : X.local_deriv_bound b) ∈ q.asIdeal
  · exact Or.inl (ideal_span_is_minimal_prime hO hπ hg0 hgq)
  by_cases h_choose_bound : (⟨h, hh⟩ : X.local_deriv_bound b) ∈ q.asIdeal
  · exact Or.inr (ideal_span_is_minimal_prime hO hπ height_bound_with_discriminant_height_and_lattice_definitions h_choose_bound)
  exact (frame_derivative_formula.elim (· (valuation_of_unit_eq_one hO hgq)) (· (valuation_of_unit_eq_one hO h_choose_bound))).elim

end valuation_localization_correspondence

theorem valuation_localization_correspondence : valuation_factorization_implies_finite_nonunit_subrings_height_valuation_transfer_2 := by
  intro hD L K _ _ _ X a ha
  choose g h hg hh height_bound_with_discriminant_height_and_lattice_definitions hgh using fun b => elements_are_fractions X b a
  have hg0 : ∀ b, g b ≠ 0 := fun b h0 => ha (by rw [hgh b, h0, zero_div])
  refine (Set.finite_iUnion fun b =>
    valuation_localization_correspondence.finite_weight_bounded_set hD X b (hg b) (hh b) (hg0 b) (height_bound_with_discriminant_height_and_lattice_definitions b)).subset ?_
  rintro O ⟨⟨h_cover_11, b, q, hO⟩, frame_derivative_formula⟩
  refine Set.mem_iUnion.2 ⟨b, h_cover_11, q, hO, ?_⟩
  by_contra hc
  push Not at hc
  exact frame_derivative_formula (by rw [hgh b, map_div₀, hc.1, hc.2, div_one])

end bounded_height_framework.height_valuation_transfer
