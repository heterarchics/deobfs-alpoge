module
public import Proofs.cross_ratio_height_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def extension_data_valuation_ring_integral_closure : Prop :=
  (∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : homogeneous_form_data F δ, f.sub_equiv_mapped_inductive → f.degenerate_orbit_count_bound B) → uniform_bound_statement_height_conjectures_and_cross_ratio

end bounded_height_framework.height_conjectures_and_cross_ratio
