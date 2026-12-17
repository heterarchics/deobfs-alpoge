import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.complex_scalar_proportional

namespace transcendence_period_bounds.quadratic_form_identities

open kz_exponential_property Matrix Complex Filter Topology Polynomial
open divisibility_constraints_full (complex_scalar_proportional)
variable {ν ι A : Type} [Fintype ν] [Fintype ι] [AddCommGroup A]

structure padic_data (π : (ν → ℂ) →+ A) (f : (ν → ℂ) → ι → ℂ) : Prop where
  surjective_cover : Function.Surjective π
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, complex_scalar_proportional (f z) (f w) ↔ π z = π w
  derivative_injectivity : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  q_bounded_closed_is_compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, π z = π w

def nonvanishing_near_zero_period_matrix_proportionality (π : (ν → ℂ) →+ A) : Prop := ∀ᶠ z in 𝓝[≠] 0, π z ≠ 0

end transcendence_period_bounds.quadratic_form_identities
