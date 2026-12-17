module
public import Proofs.modular_form_quotient
public import Proofs.eta_product_ratio

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Manifold

private lemma meromorphic_valuation_height_bounds_5_2 : MDiff modular_j_invariant_ratio :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

theorem exists_integer_sequence_property :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ qparam_expansion_property 1 1 modular_j_invariant_ratio (fun k => (a k : ℂ)) := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.j_function_integer_coefficients
  refine ⟨c, hc0, meromorphic_valuation_height_bounds_5_2, fun τ => ?_⟩
  simpa [modular_j_invariant_ratio, ModularForm.e4_cubed_over_discriminant] using hc τ

end valuation_height_bounds_3
