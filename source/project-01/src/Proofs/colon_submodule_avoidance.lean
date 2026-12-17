module
public import Proofs.integral_closure_conjectures

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integrally_closed_subalgebra_conjectures

open IsLocalRing nonZeroDivisors

theorem colon_submodule_quotient_char {B : Type*} [CommRing B] (b y r : B) :
    r ∈ (⊥ : Submodule B (B ⧸ Ideal.span {b})).colon {Ideal.Quotient.mk (Ideal.span {b}) y} ↔
      ∃ c, r * y = b * c := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  exact ⟨fun ⟨c, hc⟩ => ⟨c, by rw [← hc, mul_comm]⟩, fun ⟨c, hc⟩ => ⟨c, by rw [hc, mul_comm]⟩⟩

public theorem local_avoidance_conjecture_integrally_closed_subalgebra_conjectures_3 : local_avoidance_conjecture_integrally_closed_subalgebra_conjectures_2 := by
  intro K _ B hN hI hF x hx
  haveI := hN
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have corollary_Q : (b : K) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  have ha : Ideal.Quotient.mk (Ideal.span {b}) a ≠ 0 := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
    obtain ⟨c, hc⟩ := h
    apply hx
    have hK : ((a : B) : K) = (c : K) * b := by rw [← hc]; rfl
    have : algebraMap B K a / algebraMap B K b = c := by
      show (a : K) / b = c
      rw [hK, mul_div_assoc, div_self corollary_Q, mul_one]
    rw [this]
    exact c.2
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B _ ha
  obtain ⟨hPp, ybar, h_deriv_approx⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
  have h_colon_char : ∀ r : B, r ∈ P ↔ ∃ c, r * y = b * c := fun r => by rw [h_deriv_approx]; exact colon_submodule_quotient_char b y r
  have h_mem_colon_submodule : ∀ r : B, (∃ c, r * a = b * c) → r ∈ P := fun r h => hle ((colon_submodule_quotient_char b a r).mpr h)
  have toK : ∀ {r s c : B}, r * s = b * c → (r : K) * s = b * c := fun h => by
    have := congrArg (fun t : B => (t : K)) h
    simpa using this
  have h_mul_coe : ∀ {r s c : B}, (r : K) * s = b * c → r * s = b * c := fun h => Subtype.ext (by simpa using h)
  have hS : P.primeCompl ≤ B⁰ := Ideal.primeCompl_le_nonZeroDivisors P
  let O := Localization.subalgebra K P.primeCompl hS
  have h_mem_iff : ∀ q : K, q ∈ O ↔ ∃ c s : B, s ∉ P ∧ q = c / s := by
    intro q
    change (∃ (c s : B) (hs : s ∈ P.primeCompl), q = IsLocalization.mk' K c ⟨s, hS hs⟩) ↔ _
    simp only [IsFractionRing.mk'_eq_div]
    exact ⟨fun ⟨c, s, hs, h⟩ => ⟨c, s, hs, h⟩, fun ⟨c, s, hs, h⟩ => ⟨c, s, hs, h⟩⟩
  have element_in_b : ∀ u ∈ P, ∃ c : B, (c : K) = (y : K) / b * u ∧ u * y = b * c := by
    intro u hu
    obtain ⟨c, hc⟩ := (h_colon_char u).mp hu
    refine ⟨c, ?_, hc⟩
    have := toK hc
    rw [div_mul_eq_mul_div, eq_div_iff corollary_Q]
    linear_combination -this
  have p_ne_top : (1 : B) ∉ P := fun h => hPp.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  have key : ∃ u ∈ P, ∃ w : B, w ∉ P ∧ (w : K) = (y : K) / b * u := by
    by_contra hcon
    push_neg at hcon
    let N : Submodule B K := Submodule.map (Algebra.linearMap B K) P
    have h_poly_eval : b ∈ P := (h_colon_char b).mpr ⟨y, rfl⟩
    have valuation_bound_submodule : N ≠ ⊥ := by
      intro h
      have : (b : K) ∈ N := Submodule.mem_map_of_mem h_poly_eval
      rw [h, Submodule.mem_bot] at this
      exact corollary_Q this
    have h_noetherian_10 : N.FG := (IsNoetherian.noetherian P).map _
    have hint : IsIntegral B ((y : K) / b) := by
      refine isIntegral_of_smul_mem_submodule N valuation_bound_submodule h_noetherian_10 _ ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨c, hc, -⟩ := element_in_b u hu
      have next_witness : c ∈ P := by
        by_contra hc'
        exact hcon u hu c hc' hc
      refine ⟨c, next_witness, ?_⟩
      simp only [Algebra.linearMap_apply, smul_eq_mul]
      exact hc
    obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := B) (K := K)).mp hint
    apply p_ne_top
    refine (h_colon_char 1).mpr ⟨r, h_mul_coe ?_⟩
    have : (r : K) = y / b := hr
    rw [this]
    push_cast
    rw [mul_div_assoc', mul_comm (b : K), mul_div_assoc, div_self corollary_Q]
    ring
  obtain ⟨u, key_witness_u, w, hwP, hw⟩ := key
  have hw0 : (w : K) ≠ 0 := fun h => hwP (by rw [show w = 0 from Subtype.ext h]; exact P.zero_mem)
  have norm_nonneg_z : (y : K) / b ≠ 0 := fun h => hw0 (by rw [hw, h, zero_mul])
  have hu0 : (u : K) ≠ 0 := fun h => hw0 (by rw [hw, h, mul_zero])
  haveI : P.IsPrime := hPp
  haveI : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O P
  haveI : IsNoetherianRing O := IsLocalization.isNoetherianRing P.primeCompl O hN
  have hmax : maximalIdeal O = Ideal.span {algebraMap B O u} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P O]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro v ratio_le_sum_cross
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      obtain ⟨c, hc, -⟩ := element_in_b v ratio_le_sum_cross
      refine ⟨⟨(c : K) / w, (h_mem_iff _).mpr ⟨c, w, hwP, rfl⟩⟩, Subtype.ext ?_⟩
      show (c : K) / w * u = v
      rw [hc, hw, mul_div_mul_left _ _ norm_nonneg_z, div_mul_cancel₀ _ hu0]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ key_witness_u
  have submodule_bounded_integer_generator : ¬IsField O := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    intro h
    exact hu0 (congrArg Subtype.val h)
  have hprinc : (maximalIdeal O).IsPrincipal := ⟨⟨_, hmax⟩⟩
  haveI : ValuationRing O :=
    ((IsDiscreteValuationRing.TFAE O submodule_bounded_integer_generator) ((maximalIdeal O).IsPrincipal) (by simp) (ValuationRing O) (by simp)).mp
      hprinc
  refine ⟨O.toSubring, fun q hq => O.algebraMap_mem ⟨q, hq⟩, fun q => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨c, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) q
    obtain ⟨d, hd | hd⟩ := PreValuationRing.cond (algebraMap B O c) (algebraMap B O s)
    · by_cases hc0 : (c : K) = 0
      · left
        show (c : K) / s ∈ O
        rw [hc0, zero_div]
        exact O.zero_mem
      · right
        have : (c : K) * d = s := congrArg Subtype.val hd
        show ((c : K) / s)⁻¹ ∈ O
        rw [inv_div, ← this, mul_div_cancel_left₀ _ hc0]
        exact d.2
    · left
      have : (s : K) * d = c := congrArg Subtype.val hd
      have hs0 : (s : K) ≠ 0 := fun h => nonZeroDivisors.ne_zero hs (Subtype.ext h)
      show (c : K) / s ∈ O
      rw [← this, mul_div_cancel_left₀ _ hs0]
      exact d.2
  · obtain ⟨c, s, hs, rfl⟩ := (h_mem_iff q).mp hq
    refine ⟨c, c.2, s, s.2, fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact P.zero_mem),
      (h_mem_iff _).mpr ⟨1, s, hs, by simp⟩, div_eq_mul_inv _ _⟩
  · intro h_x_ne_zero
    obtain ⟨c, s, hs, hcs⟩ := (h_mem_iff _).mp h_x_ne_zero
    have hs0 : (s : K) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact P.zero_mem)
    apply hs
    apply h_mem_colon_submodule
    refine ⟨c, h_mul_coe ?_⟩
    have hcs' : (a : K) / b = c / s := hcs
    rw [div_eq_div_iff corollary_Q hs0] at hcs'
    linear_combination hcs'

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integrally_closed_subalgebra_conjectures
