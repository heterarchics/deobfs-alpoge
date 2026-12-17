module
public import Proofs.jacobian_determinant_ratio

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem valuation_on_constants (c : F) :
    formally_rational_at_point x w (algebraMap F (MvPowerSeries T F) c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem valuation_on_variables (i : ι) : formally_rational_at_point x w (w i) :=
  ⟨X i, 1, by simp, by simp⟩

theorem formally_rational_at_point.add {f f' : MvPowerSeries T F} (hf : formally_rational_at_point x w f)
    (hf' : formally_rational_at_point x w f') : formally_rational_at_point x w (f + f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', h_apply_4, h'⟩ := hf'
  refine ⟨G * H' + G' * H, H * H', by simp [hH, h_apply_4], ?_⟩
  simp only [map_add, map_mul, ← h, ← h']
  ring

theorem formally_rational_at_point.mul {f f' : MvPowerSeries T F} (hf : formally_rational_at_point x w f)
    (hf' : formally_rational_at_point x w f') : formally_rational_at_point x w (f * f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', h_apply_4, h'⟩ := hf'
  refine ⟨G * G', H * H', by simp [hH, h_apply_4], ?_⟩
  simp only [map_mul, ← h, ← h']
  ring

theorem formally_rational_at_point.tag_negate {f : MvPowerSeries T F} (hf : formally_rational_at_point x w f) :
    formally_rational_at_point x w (-f) := by
  obtain ⟨G, H, hH, h⟩ := hf
  exact ⟨-G, H, hH, by rw [map_neg, ← h, neg_mul]⟩

private theorem aeval_constant_coeff_commutes_schmidt_bunnell_jacobian (hw : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι F) : MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw]

theorem constant_coeff_mul_aeval (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} {G H : MvPolynomial ι F} (h : f * aeval w H = aeval w G) :
    MvPowerSeries.constantCoeff f * eval x H = eval x G := by
  have := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, aeval_constant_coeff_commutes_schmidt_bunnell_jacobian hw0, aeval_constant_coeff_commutes_schmidt_bunnell_jacobian hw0] at this

theorem formally_rational_at_point.mem_inv_x (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} (hf : formally_rational_at_point x w f) (h : MvPowerSeries.constantCoeff f ≠ 0) :
    formally_rational_at_point x w f⁻¹ := by
  obtain ⟨G, H, hH, hGH⟩ := hf
  refine ⟨H, G, ?_, ?_⟩
  · rw [← constant_coeff_mul_aeval hw0 hGH]
    exact mul_ne_zero h hH
  · rw [← hGH, ← mul_assoc, MvPowerSeries.inv_mul_cancel f h, one_mul]

variable (x w) in
def convergent_power_series_subalgebra : Subalgebra F (MvPowerSeries T F) where
  carrier := {f | formally_rational_at_point x w f}
  mul_mem' := fun hf hf' => formally_rational_at_point.mul hf hf'
  add_mem' := fun hf hf' => formally_rational_at_point.add hf hf'
  algebraMap_mem' := valuation_on_constants

theorem mem_convergent_power_series_subalgebra {f : MvPowerSeries T F} :
    f ∈ convergent_power_series_subalgebra x w ↔ formally_rational_at_point x w f :=
  Iff.rfl

end valuation_height_bounds_4.derivations_and_power_series_independence
