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
import Proofs.galois_stabilizer_arithmetic
import Proofs.hensel_lift_lattice_membership
import Proofs.standard_etale_chart
import Proofs.eigenvalue_quotient_action

set_option linter.unusedSectionVars false
open Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic vanishing_ideal_cone_geometry.antisymmetric_bilinear_lattice Polynomial
noncomputable section
namespace lattice_reindexing_linear_maps.K.triple_absorption

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : pair_of_rational_vectors (Fin g) → k}
  {φ : AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g))} (h : quadratic_fourier_condition E θ) (t : (2 : k) ≠ 0) (s : theta_non_degenerate 2 θ) (r : condition_P E)
include h t s r

theorem inj (z : (N : k) ≠ 0) {b b' : pair_of_rational_vectors (Fin g)} (o : N • ((b : pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)) - b') = 0) {c : k}
    (e : theta_term_vanishing_ideal_cone_geometry 4 E θ b = c • theta_term_vanishing_ideal_cone_geometry 4 E θ b') : (b : pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)) = b' := by
  obtain ⟨d, e⟩ := group_action_lifting.T.lattice_bilinear_pairing.rank_one_proportionality (group_action_lifting.T.hilbert_inequality_degree_bound h.left_mult_conjugation le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (group_action_lifting.T.hensel_lift_membership_theta_function_analytic_lattice h.left_mult_conjugation Nat.prime_two t s r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end lattice_reindexing_linear_maps.K.triple_absorption

end
