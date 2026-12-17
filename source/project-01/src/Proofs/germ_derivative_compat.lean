import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open bounded_height_framework_2.V.height_bound_roth_theorem

namespace germ_morphism_compatibility

theorem germ_derivative_in_set (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) {F₀ : Type} [Field F₀] [CharZero F₀] (𝒢 : Germ F₀) {a X L : ℕ}
    (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) {f : 𝒢.K} (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f) (i : Fin 𝒢.s) : 𝒢.D i f ∈ 𝒢.z.A := by
  obtain ⟨-, hypothesis_name, -, -, -, hderiv, -⟩ := hr_applied F₀ 𝒢 a X L
  have hX : 2 ≤ X := hR.2.2.1
  exact (hderiv f (𝒢.D i) hR hf fun k => (hypothesis_name hX).1.2 i k).1

end germ_morphism_compatibility

open germ_morphism_compatibility in
theorem germ_morphism_compatibility_germ_extension_and_height_bounds_2 : germ_morphism_compatibility := by
  intro hr_applied F₀ F _ _ _ _ 𝒢 𝒢' ε a X L ι g hR hg
  refine ⟨fun l => (ε.val (g l) (hg l).1).2, ?_⟩
  ext i l
  simp only [Germ.row_at_label, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  rw [(ε.deriv (g l)).1 i]
  exact (ε.val _ (germ_derivative_in_set hr_applied 𝒢 hR (hg l) i)).2

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
