import Proofs.pade_approx_presentation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix MvPowerSeries filtration_structure_module_map_teichmuller_2
open Lie (is_good_transform)
def padic_prop_statement : Prop := uniform_property_across_locals fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : matrix_inverse_data _ m R) (a' : matrix_inverse_data _ m R') (U V : presentation_data_pade_approximation_main p e.W m) N
  (I : lifting_data_pade_approximation_main p e.H e.μ e.sigma_on_W (4 * N + 1) a U) (I' : lifting_data_pade_approximation_main p e.H e.μ e.sigma_on_W (4 * N + 1) a V) π, ∀ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (F : V.S →+* r.O), a.base_change_data p e.H e.μ ⊤ → a'.base_change_data p e.H e.μ ⊤ → a'.theta_function_properties_trace_identities_and_valuation_bounds p → I.coprime_polynomial_existence I' π →
    is_good_transform e.H.L g → strict_weight_vanishing e.H e.μ g → (∀ d, derivation_compatibility_condition_p_adic_valuation_galois_2 e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → is_eisenstein_conjugate p e.H a' I'.c.φ y G' →
    commutes_with_all_tovs I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → fixes_low_vectors r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      product_dimension_structure π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})

end almost_complex_lattice_automorphic.pade_approximation_main
