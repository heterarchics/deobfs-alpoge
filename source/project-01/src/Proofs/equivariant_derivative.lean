import Proofs.spectral_sl2_analytic_2
import Proofs.contdiff_gamma_composition

set_option autoImplicit false
noncomputable section
open Complex
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem implies_opaque_to_opaque : Gamma_properties → clifford_module_axioms → derivative_identities_axioms → equivariant_derivative_axiom := by
  intro ga _ dl n V _ _ _ G f τ y hτ hf
  let ap : E n → (E n →L[ℝ] V) →ₗ[ℂ] V := fun x => ⟨⟨fun L => L x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (E n →L[ℝ] V) →ₗ[ℂ] V, ∀ f y, G.vec_val_eq_is_prop f y = D (fderiv ℝ f y) :=
    ⟨∑ j, (G.a j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) - I • ap (Pi.single j I))) +
      ∑ j, (G.b j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) + I • ap (Pi.single j I))), fun f y => by
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      rfl⟩
  rw [hD, hD]
  exact grid_pair.padic_alg_cl_nat_cast D G.e G.Γ G.quadratic_form_gamma_determinant G.cyc G.gamma_det_eq G.h_gamma_equivariant (ga n V G).2.2.1
    (fun f y hf φ hφ => by simpa only [hD] using (dl n V G f y hf).2.2.2.2.2.2.2.2.2.1 φ hφ) hτ hf

end ideal_saturation_main_theorems.spectral_sl2_analytic
