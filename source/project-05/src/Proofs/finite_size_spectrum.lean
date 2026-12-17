module
public import Proofs.spectrum_conjecture_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height Module

namespace log_height_entry_bounds

variable {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]

theorem exists_equal_log_height_with_bounded_entries (v : ι → F) :
    ∃ w : ι → F, logHeight w = logHeight v ∧ ∀ q, logHeight₁ (w q) ≤ logHeight v := by
  by_cases boolean_component_weight : v = 0
  · subst boolean_component_weight
    refine ⟨0, rfl, fun q => ?_⟩
    simp [logHeight_zero]
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp boolean_component_weight
    refine ⟨(v p)⁻¹ • v, logHeight_smul_eq_logHeight v (inv_ne_zero hp), fun q => ?_⟩
    have hcomp : ![v q, v p] = v ∘ ![q, p] := by
      funext i
      fin_cases i <;> rfl
    calc logHeight₁ (((v p)⁻¹ • v) q) = logHeight₁ (v q / v p) := by
          simp [div_eq_inv_mul]
      _ = logHeight ![v q, v p] := logHeight₁_div_eq_logHeight _ _
      _ ≤ logHeight v := hcomp ▸ logHeight_comp_le _ v

theorem log_height_values_bounded_by_B_finite (B : ℝ) : {s : ℝ | s ≤ B ∧ ∃ v : ι → F, logHeight v = s}.Finite := by
  refine ((Set.Finite.pi' (t := fun _ : ι => {t : F | logHeight₁ t ≤ B})
    fun _ => finite_setOfPred_logHeight₁_le F B).image logHeight).subset ?_
  rintro s ⟨hs, v, rfl⟩
  obtain ⟨w, hw, hwq⟩ := exists_equal_log_height_with_bounded_entries v
  exact ⟨w, fun q => (hwq q).trans hs, hw⟩

end log_height_entry_bounds

theorem finite_size_spectrum_main_result : log_height_entry_bounds := by
  intro F _ _ δ X
  refine ((log_height_entry_bounds.log_height_values_bounded_by_B_finite (F := F) (ι := Fin 2 × Fin (δ + 1))
    (X - finrank ℚ F)).image (· + (finrank ℚ F : ℝ))).subset ?_
  rintro s ⟨hs, g, rfl⟩
  exact ⟨g.size - finrank ℚ F, ⟨by linarith, _, by unfold homogeneous_form_data.size; ring⟩, by ring⟩

end bounded_height_framework.height_conjectures_and_cross_ratio
