import Proofs.nondegenerate_polynomial
import Proofs.poly_substitution_coefficients
set_option autoImplicit false

namespace derivation_frame_existence.spectral_sl2_analytic

theorem main_implication_chain_spectral_sl2_analytic_2 : coefficient_height_control → subst_properties → subst_analytic_limit_properties := by
  intro sz sl n d
  obtain ⟨-, ⟨s, -, hs⟩, -, block_map⟩ := sz n d
  have hom : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (F : hermitian_complex_structure n), F.IsHomogeneous d → (subst g F).IsHomogeneous d := fun g F => (sl ℂ n d g 1 F).2.2.1
  have hs' := fun F h => (hs F h).1
  exact ⟨fun g Φ t₀ hg h => ⟨height_bound_thue_siegel.and_of_pred hs' hg h, h.2.mono fun t => hom _ _⟩, fun T l g g₀ Φ F hg h => ⟨hom _ _ h.1, h.2.1.mono fun t => hom _ _, height_bound_thue_siegel.limsup_ratio hs' hg h⟩,
    fun g Y Φ η t₀ h v => height_bound_thue_siegel.shift_deriv hs' g Y h v ((block_map Φ t₀ h).2.2 η v).1⟩

end derivation_frame_existence.spectral_sl2_analytic
