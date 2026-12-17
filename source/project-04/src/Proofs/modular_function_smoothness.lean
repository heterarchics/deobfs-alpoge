module
public import Proofs.rational_modular_forms
public import Proofs.eta_product_ratio

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Manifold

private lemma j_is_mdiff_valuation_height_bounds_5_3 : MDiff modular_j_invariant_ratio :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

theorem exists_integer_sequence_satisfying_condition :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ qexp_weakly_holomorphic 1 1 modular_j_invariant_ratio (fun k => (a k : ℂ)) := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.j_function_integer_coefficients
  refine ⟨c, hc0, j_is_mdiff_valuation_height_bounds_5_3, fun τ => ?_⟩
  simpa [modular_j_invariant_ratio, ModularForm.e4_cubed_over_discriminant] using hc τ

end valuation_height_bounds_4
