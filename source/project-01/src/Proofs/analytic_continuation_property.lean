import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.exponential_object_data
import Proofs.schematization_data

namespace axiom_bundle

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain galois_stabilizer_arithmetic
variable {K F : field_structure_def}

def analytic_continuation_property_kz_exponential_property : Prop :=
  ∀ (K : field_structure_def) (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ valuation_ring_structure X σ), schematization_data t u →
    ∃ v : (Fin (dim X) → ℂ) →+ valuation_ring_structure X τ, schematization_data t v

end axiom_bundle
