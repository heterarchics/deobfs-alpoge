import Proofs.height_approximation_bounds
import Proofs.height_presentation_bounds

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open Module NumberField

def minimal_bound_def : pair_height_function := fun _ _ _ P => sInf {h | P.pair_height_property h}

def uniform_bound_property_field_extension_valuation_2 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → bounded_height_by_presentation γ n minimal_bound_def

def growth_bound_with_error_function (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F),
  finrank ℚ F ≤ s → 2 < 2 * P.C.genus_2 + P.frame_degree → P.C.genus_2 + P.frame_degree ≤ s →
    minimal_bound_def F P ≤ (1 + 1 / (s + 1)) * P.arithmetic_invariant + G s

theorem uniform_bound_from_additive_error_and_height_shift (weil_function_preserved : additive_error_bound) (affine_ratio_map : exact_height_shift_field_extension_valuation_2) : uniform_bound_property_field_extension_valuation_2 := by
  intro γ n hn hyp Φ
  obtain ⟨c, hc⟩ := weil_function_preserved γ (n - 1) (by omega) Φ.togeometric_setup_structure _ _ _ _ _ Φ.composition_is_well_behaved Φ.pos Φ.presentation
  obtain ⟨c', hc'⟩ := affine_ratio_map γ (n - 1) (by omega) Φ.togeometric_setup_structure _ _ _ _ _ Φ.composition_is_well_behaved Φ.pos Φ.presentation
  refine ⟨max c c', fun F _ _ P w gen hw => ?_⟩
  have low : w - c ∈ lowerBounds {h | P.pair_height_property h} := fun h hh => sub_le_iff_le_add.2 (hc F P w gen hw h hh)
  have h₁ : minimal_bound_def F P ≤ w + c' := csInf_le ⟨_, low⟩ (hc' F P w gen hw)
  have h₂ : w - c ≤ minimal_bound_def F P := le_csInf ⟨_, hc' F P w gen hw⟩ low
  exact abs_le.2 ⟨by linarith [le_max_left c c'], by linarith [le_max_right c c']⟩

theorem growth_bound_from_disc_mordell_and_error_bound {G : ℕ → ℕ} (all : distance_completeness) (weil_function_preserved : additive_error_bound) (affine_ratio_map : height_upper_bound_with_growth G) :
    growth_bound_with_error_function G := by
  intro s F _ _ P deg hyp le
  obtain ⟨N, Φ, hΦ⟩ := all _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := weil_function_preserved _ _ hyp (Φ i).togeometric_setup_structure _ _ _ _ _ (Φ i).composition_is_well_behaved (Φ i).pos (Φ i).presentation
  exact csInf_le ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩ (affine_ratio_map s F P deg le)

end bounded_height_framework.smooth_proper_integral_curve
