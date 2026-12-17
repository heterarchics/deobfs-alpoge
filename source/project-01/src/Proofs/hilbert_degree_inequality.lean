import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.teichmuller_polarization
import Proofs.integral_lattice_valuation
import Proofs.antisymmetric_bilinear_lattice
import Proofs.lattice_norm_geometry
import Proofs.gauss_sum_quadratic_forms
import Proofs.theta_function_lattice
import Proofs.theta_function_lattice_4

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K vanishing_ideal_cone_geometry Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ axiom_bundle.valuation_ring_structure B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}
namespace polarization_lattice_membership

section
open MvPolynomial antisymmetric_bilinear_lattice

end

open approximation_hypotheses_valuation_definitions

end polarization_lattice_membership

open polarization_lattice_membership

theorem hilbert_inequality_degree_bound {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : pair_of_rational_vectors (Fin g) → k} (h : theta_function_axiomatization r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : theta_non_degenerate r θ) : weighted_homogeneous_polynomial_law_theta_function_analytic_lattice r (theta_term_vanishing_ideal_cone_geometry (r ^ 2) E θ) := field_predicate_transfer h hr h₀ hs

end group_action_lifting.T
