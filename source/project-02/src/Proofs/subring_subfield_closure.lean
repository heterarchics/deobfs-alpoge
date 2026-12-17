import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace bounded_exponent_polynomials

theorem point_in_open_range_via_stalk {ι K : Type} [Field K] (w : ι → K) {x : K}
    (hx : x ∈ Subring.closure (Set.range w)) :
    x ∈ Set.range (MvPolynomial.eval₂Hom (Int.castRingHom K) w) := by
  have hle : Subring.closure (Set.range w) ≤
      (MvPolynomial.eval₂Hom (Int.castRingHom K) w).range := by
    rw [Subring.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, by simp⟩
  exact hle hx

theorem index_one_index_type_constructors_3 {ι K : Type} [Field K] (w : ι → K) {x : K}
    (hx : x ∈ Subfield.closure (Set.range w)) :
    ∃ d ∈ Subring.closure (Set.range w), d ≠ 0 ∧ d * x ∈ Subring.closure (Set.range w) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  by_cases h : z = 0
  · exact ⟨1, Subring.one_mem _, one_ne_zero, by simp [h]⟩
  · refine ⟨z, hz, h, ?_⟩
    have e : z * (y / z) = y := by field_simp
    rw [e]
    exact hy

end bounded_exponent_polynomials

theorem bounded_exponent_polynomials : cone_lift_transfer_2 := by
  intro _ ι K _ w α hα
  obtain ⟨p, hp0, hpα⟩ := hα
  set S := Subring.closure (Set.range w) with h_s_def_3
  let q : Polynomial K := p.map (algebraMap (Subfield.closure (Set.range w)) K)
  have zero_character_bounded_denominator : q ≠ 0 := (Polynomial.map_ne_zero_iff
    (algebraMap (Subfield.closure (Set.range w)) K).injective).2 hp0
  have eval_eq_deriv : q.eval α = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpα
  have h_deg : ∀ n, q.coeff n ∈ Subfield.closure (Set.range w) := fun n => by
    simp only [q, Polynomial.coeff_map]
    exact (p.coeff n).2
  choose d h_sum_in_span moller_character_formula hdx using fun n => bounded_exponent_polynomials.index_one_index_type_constructors_3 w (h_deg n)
  let D : K := ∏ n ∈ q.support, d n
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => moller_character_formula n
  let r : Polynomial K := Polynomial.C D * q
  have hr : ∀ n, r.coeff n ∈ S := by
    intro n
    simp only [r, D, Polynomial.coeff_C_mul]
    by_cases hn : n ∈ q.support
    · rw [← Finset.prod_erase_mul _ _ hn, mul_assoc]
      exact S.mul_mem (S.prod_mem fun m _ => h_sum_in_span m) (hdx n)
    · rw [Polynomial.notMem_support_iff.1 hn, mul_zero]
      exact S.zero_mem
  have hlift : r ∈ Polynomial.lifts (MvPolynomial.eval₂Hom (Int.castRingHom K) w) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact bounded_exponent_polynomials.point_in_open_range_via_stalk w (hr n)
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts r).1 hlift
  refine ⟨P, ?_, ?_⟩
  · rw [hP]
    exact mul_ne_zero (Polynomial.C_ne_zero.2 hD0) zero_character_bounded_denominator
  · rw [hP]
    simp [Polynomial.IsRoot, r, eval_eq_deriv]

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
