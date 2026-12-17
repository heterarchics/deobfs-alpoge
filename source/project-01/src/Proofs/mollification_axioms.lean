import Proofs.spectral_sl2_analytic_2
import Proofs.convolution_smoothness_2

set_option autoImplicit false
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem mollification_axioms_hold : mollification_axioms := by
  intro n F F' Z _ _ _ _ _ _ _ ν _ φ K f hφ ⟨hK, hf, h0⟩
  have cf : HasCompactSupport f := .intro hK h0
  have := FiniteDimensional.complete ℝ F'
  exact ⟨fun m u hm m0 _ h => weight_decomposition_proximity.computable_binary_composition_computable_function_closure_5 hφ (g := fun y => ‖f y‖) (u := fun y => ‖u y‖) hf.continuous.norm cf.norm hm m0 (fun _ => norm_nonneg _) h,
    fun c ε hc hε => ⟨⟨hK.cthickening, weight_decomposition_proximity.mollified_smooth hφ hc hf cf, weight_decomposition_proximity.support_function_set h0 hε⟩, fun y => (weight_decomposition_proximity.shift_deriv hφ hc hf cf y).2⟩⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
