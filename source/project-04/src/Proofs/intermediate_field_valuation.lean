module
public import Proofs.torsion_bound_weierstrass
import Proofs.prime_ideal_valuation

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem valuation_bound_for_intermediate_field {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l.Prime) {x : L} (hx : x ∈ E) (h : 0 < valuation_log_at w x) :
    valuation_log_at w (l : L) ≤ finrank ℚ E * valuation_log_at w x := by
  let u : HeightOneSpectrum (𝓞 E) :=
    ⟨w.asIdeal.under (𝓞 E), Ideal.IsPrime.under _ _, Ideal.IsIntegral.under_ne_bot (𝓞 E) w.ne_bot⟩
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have add_order_eq_n (y : E) : valuation_log_at w (algebraMap E L y) =
      (u.asIdeal.ramificationIdx' w.asIdeal : ℤ) * valuation_log_at u y := by
    simp only [valuation_log_at, ← HeightOneSpectrum.valuation_liesOver L u w y, WithZero.log_pow,
      nsmul_eq_mul, mul_neg]
  set e : ℕ := u.asIdeal.ramificationIdx' w.asIdeal
  have hx' : valuation_log_at w x = e * valuation_log_at u ⟨x, hx⟩ := add_order_eq_n ⟨x, hx⟩
  have hl' : valuation_log_at w (l : L) = e * valuation_log_at u (l : E) := by rw [← add_order_eq_n, map_natCast]
  have hpos : 0 < valuation_log_at u ⟨x, hx⟩ := by
    rw [hx'] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hle : valuation_log_at u (l : E) ≤ finrank ℚ E := by
    by_cases hlu : (l : 𝓞 E) ∈ u.asIdeal
    · exact (valuation_at_prime_bounded u hl hlu).2
    · have h0 : valuation_log_at u (l : E) = 0 := by
        rw [valuation_log_at, ← map_natCast (algebraMap (𝓞 E) E) l, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff.2 hlu, WithZero.log_one, neg_zero]
      rw [h0]
      positivity
  rw [hl', hx']
  have he : (0 : ℤ) ≤ e := by positivity
  calc (e : ℤ) * valuation_log_at u (l : E) ≤ e * finrank ℚ E := mul_le_mul_of_nonneg_left hle he
    _ ≤ e * (finrank ℚ E * valuation_log_at u ⟨x, hx⟩) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hpos) he
    _ = finrank ℚ E * (e * valuation_log_at u ⟨x, hx⟩) := by ring

theorem exists_small_intermediate_field {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a b : F →+* L) (x : F) :
    ∃ E : IntermediateField ℚ L, a x ∈ E ∧ b x ∈ E ∧ finrank ℚ E ≤ finrank ℚ F ^ 2 := by
  let a' := a.toRatAlgHom
  let b' := b.toRatAlgHom
  refine ⟨a'.fieldRange ⊔ b'.fieldRange, (le_sup_left : a'.fieldRange ≤ _) ⟨x, rfl⟩,
    (le_sup_right : b'.fieldRange ≤ _) ⟨x, rfl⟩, ?_⟩
  refine (IntermediateField.finrank_sup_le _ _).trans (le_of_eq ?_)
  rw [← a'.equivFieldRange.toLinearEquiv.finrank_eq, ← b'.equivFieldRange.toLinearEquiv.finrank_eq,
    sq]

end valuation_height_bounds_4.entropy_structure
