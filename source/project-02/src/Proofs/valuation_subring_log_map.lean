import Proofs.valuation_wronskian_implications

namespace bounded_height_framework.schneider_transcendence_height.formal_smoothness_dual_derivations

private noncomputable def valuation_to_value_group_unit {L : Type} [Field L] (obtain_extension : ValuationSubring L) (y : L) :
    (obtain_extension.ValueGroup)ˣ := by
  classical
  exact if hy : y = 0 then 1 else Units.mk0 (obtain_extension.valuation y) ((map_ne_zero _).mpr hy)

private lemma valuation_to_unit_coeq {L : Type} [Field L] (obtain_extension : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    (valuation_to_value_group_unit obtain_extension y : obtain_extension.ValueGroup) = obtain_extension.valuation y := by
  simp [valuation_to_value_group_unit, hy]

theorem exists_nonvanishing_valuation_log {L : Type} [Field L] (obtain_extension : ValuationSubring L) {x : L} (hx : x ≠ 0)
    (frame_derivative_formula : obtain_extension.valuation x ≠ 1) : ∃ l : L → ℚ, valuation_function_property obtain_extension l ∧ l x ≠ 0 := by
  let g : Additive (obtain_extension.ValueGroup)ˣ := Additive.ofMul (valuation_to_value_group_unit obtain_extension x)
  have hi : Function.Injective (zmultiplesHom _ g) := by
    refine (injective_iff_map_eq_zero _).mpr fun n hn => ?_
    have h1 : (valuation_to_value_group_unit obtain_extension x) ^ n = 1 := congrArg Additive.toMul hn
    have h2 : (obtain_extension.valuation x) ^ n = 1 := by
      rw [← valuation_to_unit_coeq obtain_extension hx, ← Units.val_zpow_eq_zpow_val, h1, Units.val_one]
    exact (zpow_eq_one_iff_right₀ zero_le frame_derivative_formula).mp h2
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom _ hi
    (Int.castAddHom ℚ)
  refine ⟨fun y => f (Additive.ofMul (valuation_to_value_group_unit obtain_extension y)), ⟨fun y z hy hz => ?_, fun y hy => ?_⟩, ?_⟩
  · have : valuation_to_value_group_unit obtain_extension (y * z) = valuation_to_value_group_unit obtain_extension y * valuation_to_value_group_unit obtain_extension z := by
      ext
      simp [valuation_to_unit_coeq obtain_extension (mul_ne_zero hy hz), valuation_to_unit_coeq obtain_extension hy, valuation_to_unit_coeq obtain_extension hz]
    simp only [this, ofMul_mul, map_add]
  · have : valuation_to_value_group_unit obtain_extension y = 1 := by
      by_cases hy0 : y = 0
      · simp [valuation_to_value_group_unit, hy0]
      · ext
        simp [valuation_to_unit_coeq obtain_extension hy0, hy]
    simp [this]
  · have := DFunLike.congr_fun hf 1
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, zmultiplesHom_apply, one_smul,
      Int.coe_castAddHom, Int.cast_one] at this
    simp [g, this]

theorem lift_derivation_to_base {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ obtain_extension : ValuationSubring L, ∀ x : K, algebraMap K L x ∈ obtain_extension ↔ x ∈ O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map (algebraMap K L)).exists_le_valuationSubring
  refine ⟨B, fun x => ⟨fun hx => ?_, fun hx => hle ⟨x, hx, rfl⟩⟩⟩
  by_contra h_x_ne_zero
  have hx0 : x ≠ 0 := by rintro rfl; exact h_x_ne_zero O.zero_mem
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_x_ne_zero
  let y : (O.toLocalSubring.map (algebraMap K L)).toSubring :=
    ⟨algebraMap K L x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x, hx⟩, Subtype.ext ?_⟩
    change algebraMap K L x⁻¹ * algebraMap K L x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨⟨z, w, hw, rfl⟩, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  have : algebraMap K L x⁻¹ * algebraMap K L w = 1 := congrArg Subtype.val hz
  rw [← map_mul, ← map_one (algebraMap K L), (algebraMap K L).injective.eq_iff,
    inv_mul_eq_iff_eq_mul₀ hx0, mul_one] at this
  exact h_x_ne_zero (this ▸ hw)

end bounded_height_framework.schneider_transcendence_height.formal_smoothness_dual_derivations
