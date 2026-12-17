import Proofs.aeval_order_formula

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.valuation_ring_reduction

theorem exists_r_mu_bound {L K k : Type} [Field L] [Field K] [Field k] [Algebra L K] (O : ValuationSubring L)
    (V : ValuationSubring K) (red : V →+* k⸨X⸩) (ρ : O →+* k)
    (h_transfer_zero : ∀ h : V, red h = 0 ↔ V.valuation (h : K) < 1)
    (hO : ∀ c : L, algebraMap L K c ∈ V ↔ c ∈ O)
    (hρ : ∀ c : O, ∃ h : V, (h : K) = algebraMap L K c ∧ red h = HahnSeries.C (ρ c))
    (z₀ : V) (hz : (red z₀).order < 0) :
    ∀ q ∈ IntermediateField.adjoin L {(z₀ : K)}, ∀ hq : q ∈ V, ∃ P Q : Polynomial k, Q ≠ 0 ∧
      red ⟨q, hq⟩ * Polynomial.aeval (red z₀) Q = Polynomial.aeval (red z₀) P := by
  classical
  intro q h_q_3 hq
  let ψ : O →+* V := ((algebraMap L K).comp O.subtype).codRestrict V (fun c => (hO c).mpr c.2)
  have h_comp_eq_2 : red.comp ψ = (HahnSeries.C : k →+* k⸨X⸩).comp ρ := by
    ext c
    obtain ⟨h, h1, h2⟩ := hρ c
    have e : ψ c = h := Subtype.ext h1.symm
    simp only [RingHom.comp_apply, e, h2]
  have h_integral_closure_prop : (algebraMap k k⸨X⸩) = HahnSeries.C := RingHom.ext (LaurentSeries.algebraMap_apply k)
  have hcoe : ∀ P0 : Polynomial O,
      ((P0.eval₂ ψ z₀ : V) : K) = Polynomial.aeval (z₀ : K) (P0.map O.subtype) := by
    intro P0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact Polynomial.hom_eval₂ P0 ψ V.subtype z₀
  have h_main_bound_4 : ∀ P0 : Polynomial O, red (P0.eval₂ ψ z₀) = Polynomial.aeval (red z₀) (P0.map ρ) := by
    intro P0
    rw [Polynomial.hom_eval₂, h_comp_eq_2, Polynomial.aeval_def, Polynomial.eval₂_map, h_integral_closure_prop]
  have hunit : ∀ P0 : Polynomial O, P0.map ρ ≠ 0 → V.valuation ((P0.eval₂ ψ z₀ : V) : K) = 1 := by
    intro P0 hP0
    have h1 := (aeval_order_formula.aeval_order_even (red z₀) hz (P0.map ρ) hP0).1
    rw [← h_main_bound_4] at h1
    exact le_antisymm (V.valuation_le_one _) (not_lt.mp ((h_transfer_zero _).not.mp h1))
  have hnorm : ∀ P : Polynomial L, P ≠ 0 → ∃ a : L, a ≠ 0 ∧ ∃ P0 : Polynomial O,
      P0.map O.subtype = Polynomial.C a⁻¹ * P ∧ P0.map ρ ≠ 0 := by
    intro P hP
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image P.support (fun i => O.valuation (P.coeff i))
      (Polynomial.support_nonempty.mpr hP)
    have ha : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hle : ∀ n, O.valuation (P.coeff n) ≤ O.valuation (P.coeff i) := by
      intro n
      by_cases hn : P.coeff n = 0
      · rw [hn, map_zero]; exact zero_le
      · exact hmax n (Polynomial.mem_support_iff.mpr hn)
    have hmem : ∀ n, (Polynomial.C (P.coeff i)⁻¹ * P).coeff n ∈ O := by
      intro n
      rw [Polynomial.coeff_C_mul]
      apply O.mem_of_valuation_le_one
      rw [map_mul, map_inv₀]
      have frame_derivative_formula : O.valuation (P.coeff i) ≠ 0 := by simpa using ha
      calc (O.valuation (P.coeff i))⁻¹ * O.valuation (P.coeff n)
          ≤ (O.valuation (P.coeff i))⁻¹ * O.valuation (P.coeff i) := by gcongr; exact hle n
        _ = 1 := inv_mul_cancel₀ frame_derivative_formula
    have hp : (↑(Polynomial.C (P.coeff i)⁻¹ * P).coeffs : Set L) ⊆ O.toSubring := by
      intro c hc
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact hmem n
    refine ⟨P.coeff i, ha, (Polynomial.C (P.coeff i)⁻¹ * P).toSubring O.toSubring hp,
      Polynomial.map_toSubring _ _ hp, fun h0 => ?_⟩
    have hc := congrArg (fun p => Polynomial.coeff p i) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    have h1 : ((Polynomial.C (P.coeff i)⁻¹ * P).toSubring O.toSubring hp).coeff i = 1 := by
      apply Subtype.ext
      rw [Polynomial.coeff_toSubring, Polynomial.coeff_C_mul, inv_mul_cancel₀ ha]
      rfl
    rw [h1, map_one] at hc
    exact one_ne_zero hc
  by_cases zero_character_bounded_denominator : q = 0
  · subst zero_character_bounded_denominator
    refine ⟨0, 1, one_ne_zero, ?_⟩
    have : (⟨0, hq⟩ : V) = 0 := rfl
    rw [this, map_zero, zero_mul, map_zero]
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff (F := L) q).mp h_q_3
  have hPz : Polynomial.aeval (z₀ : K) P ≠ 0 := fun h => zero_character_bounded_denominator (by rw [hPQ, h, zero_div])
  have hQz : Polynomial.aeval (z₀ : K) Q ≠ 0 := fun h => zero_character_bounded_denominator (by rw [hPQ, h, div_zero])
  have hP : P ≠ 0 := fun h => hPz (by rw [h, map_zero])
  have hQ : Q ≠ 0 := fun h => hQz (by rw [h, map_zero])
  obtain ⟨a, ha, P0, hP0, h_norm_witness⟩ := hnorm P hP
  obtain ⟨b, hb, vandermonde_and_nonvanishing, h_log_height_nonneg_2, h_norm_condition⟩ := hnorm Q hQ
  have hPe : Polynomial.aeval (z₀ : K) P = algebraMap L K a * ((P0.eval₂ ψ z₀ : V) : K) := by
    rw [hcoe, hP0, map_mul, Polynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hQe : Polynomial.aeval (z₀ : K) Q = algebraMap L K b * ((vandermonde_and_nonvanishing.eval₂ ψ z₀ : V) : K) := by
    rw [hcoe, h_log_height_nonneg_2, map_mul, Polynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
  have hP1 := hunit P0 h_norm_witness
  have h_q_plus_one_bound := hunit vandermonde_and_nonvanishing h_norm_condition
  have h_eval_ne_zero_17 : ((P0.eval₂ ψ z₀ : V) : K) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have h_eval_nonzero : ((vandermonde_and_nonvanishing.eval₂ ψ z₀ : V) : K) ≠ 0 := fun h => by rw [h, map_zero] at h_q_plus_one_bound; exact zero_ne_one h_q_plus_one_bound
  have h_derivative_bound_5 : algebraMap L K b ≠ 0 := (map_ne_zero _).mpr hb
  have hqc : q * ((vandermonde_and_nonvanishing.eval₂ ψ z₀ : V) : K) = algebraMap L K (a / b) * ((P0.eval₂ ψ z₀ : V) : K) := by
    rw [hPQ, hPe, hQe, map_div₀]
    field_simp
  have c_in_span : algebraMap L K (a / b) ∈ V := by
    apply V.mem_of_valuation_le_one
    have h := congrArg V.valuation hqc
    rw [map_mul, map_mul, hP1, h_q_plus_one_bound, mul_one, mul_one] at h
    rw [← h]
    exact V.valuation_le_one ⟨q, hq⟩
  have c_choice_2 : a / b ∈ O := (hO _).mp c_in_span
  have fiber_product_construction : (⟨q, hq⟩ : V) * vandermonde_and_nonvanishing.eval₂ ψ z₀ = ψ ⟨a / b, c_choice_2⟩ * P0.eval₂ ψ z₀ := Subtype.ext hqc
  refine ⟨Polynomial.C (ρ ⟨a / b, c_choice_2⟩) * P0.map ρ, vandermonde_and_nonvanishing.map ρ, h_norm_condition, ?_⟩
  have h := congrArg red fiber_product_construction
  rw [map_mul, map_mul, h_main_bound_4, h_main_bound_4] at h
  rw [h, map_mul, Polynomial.aeval_C]
  congr 1
  rw [← RingHom.comp_apply red ψ, h_comp_eq_2, RingHom.comp_apply, h_integral_closure_prop]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.valuation_ring_reduction
