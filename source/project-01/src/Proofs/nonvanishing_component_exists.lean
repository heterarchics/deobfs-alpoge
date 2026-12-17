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
import Proofs.taylor_coefficient_relations

set_option linter.unusedSectionVars false
open Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic vanishing_ideal_cone_geometry.antisymmetric_bilinear_lattice Polynomial
noncomputable section
namespace lattice_reindexing_linear_maps.K.triple_absorption

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : pair_of_rational_vectors n → k}
  {u u' φ : AddMonoid.End (pair_of_rational_vectors n ⧸ growth_condition_transcendence_degree_bounds_6 n)} {m m' q : ℕ}
variable (h : quadratic_fourier_condition E θ) (t : (2 : k) ≠ 0) (s : theta_non_degenerate 2 θ)
include h
include s

theorem nonvanishing_component_exists (a : pair_of_rational_vectors n) : ∃ i, theta_term_vanishing_ideal_cone_geometry 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := taylor_coefficient_factorization E (double_beta_in_set_implies_quadruple m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.left_mult_conjugation (4 • a)).symm.trans_ne (mul_ne_zero (e_ne_zero_x h.left_mult_conjugation _) o))⟩

include t
end lattice_reindexing_linear_maps.K.triple_absorption

end
