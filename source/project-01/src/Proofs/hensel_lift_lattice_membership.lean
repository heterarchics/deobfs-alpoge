import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.lattice_bilinear_pairing

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K vanishing_ideal_cone_geometry Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ axiom_bundle.valuation_ring_structure B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}

theorem hensel_lift_membership_theta_function_analytic_lattice {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : pair_of_rational_vectors (Fin g) → k} (h : theta_function_axiomatization r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : theta_non_degenerate r θ) (he : condition_P E) {a : pair_of_rational_vectors (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ growth_condition_transcendence_degree_bounds_6 _) {c : k}
    (hc : theta_term_vanishing_ideal_cone_geometry (r ^ 2) E θ a = c • theta_term_vanishing_ideal_cone_geometry (r ^ 2) E θ 0) : a ∈ growth_condition_transcendence_degree_bounds_6 _ :=
  lattice_bilinear_pairing.inj h hr h₀ hs he hm ha hc

end group_action_lifting.T
