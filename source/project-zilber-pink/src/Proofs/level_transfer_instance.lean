import Proofs.graded_hopf_torus_diag
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_property
import Proofs.p_adic_valuation_galois_chain
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {Λ Λ' : lie_algebra_basis_structure l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : sq_matrix n R} {ϖ : Rˣ}
variable {R' : Type} [CommRing R'] (φ : R →+* R')
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : sq_matrix n K} (φ : discrete_valuation_structure_root_group_frobenius O ϖ)
include φ
variable (γ' : conjunction_prop_special_vectors_and_weights H O.toSubring)
include γ'
omit φ γ'
theorem level_4_to_level_5_transfer : filtration_structure_module_map_teichmuller_2.field_ring_extension_property := fun _ _ _ σ => σ.factorial_unit_implies_H_properties.compose_bounded_search_witness fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  main_height_and_denominator_result ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
