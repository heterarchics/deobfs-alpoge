module
public import Proofs.galois_torsion_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField

theorem height_one_ramification_index_formula {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a : F →+* L) (w : HeightOneSpectrum (𝓞 L)) (P : HeightOneSpectrum (𝓞 F))
    (h_in_annihilator : ∀ x : 𝓞 F, x ∈ P.asIdeal ↔ w.valuation L (a x) < 1) (x : F) :
    (ramification_index_of_height_one (F := ℚ) w : ℤ) * valuation_log_at P x =
      (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * valuation_log_at w (a x) := by
  let := a.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hlo : w.asIdeal.LiesOver P.asIdeal := by
    refine ⟨Ideal.ext fun y => ?_⟩
    rw [h_in_annihilator y, Ideal.under_def, Ideal.mem_comap,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    rfl
  have complex_sign_to_zmod2 := HeightOneSpectrum.valuation_liesOver L P w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot] at complex_sign_to_zmod2
  have h_fiber_product : w.asIdeal.ramificationIdx (𝓞 ℚ) =
      P.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower _ _
  have hax : algebraMap F L x = a x := rfl
  unfold valuation_log_at ramification_index_of_height_one
  rw [← hax, ← complex_sign_to_zmod2, WithZero.log_pow, h_fiber_product]
  push_cast
  simp only [nsmul_eq_mul]
  ring

end valuation_height_bounds_4.entropy_structure
