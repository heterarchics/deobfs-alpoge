import Proofs.adic_embedding_rigidity

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
def valuation_power_of_prime : Prop := ∀ (r q : ℕ) (a : ℂ) (O : ValuationSubring ℂ), IsAlgebraic ℚ a → a ≠ 0 → ramification_controlled_set r a → q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → ∃ t : ℤ, O.valuation a = O.valuation (q : ℂ) ^ t
def opaque_prop_composite_with_structural_conditions : Prop := ∀ (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (g : ℕ) U ρ σ y u (τ : matrix_quadratic_form_bounds.triplet_structure g) v, Real D U ρ y τ → (S.C D).is_Galois_equivariant_pair σ y y u →
  matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v → matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 → approx_agreement_structure U ρ u v
end almost_complex_lattice_automorphic.integer_matrix_properties
