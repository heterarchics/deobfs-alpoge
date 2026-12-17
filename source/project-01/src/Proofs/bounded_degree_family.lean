module
public import Proofs.cross_ratio_height_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def reduction_map_structure : Prop :=
  (∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : coprime_homogeneous_pair F δ, f.sub_equiv_mapped_inductive → f.bounded_degenerate_points B) → uniform_bound_statement_height_conjectures_and_cross_ratio

end bounded_height_framework_2.height_conjectures_and_cross_ratio
