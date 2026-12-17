module
public import Proofs.height_one_weighted_bounds
public import Proofs.elliptic_invariants_lattice
public import Proofs.lattice_approximation
public import Proofs.j_invariant_height_bounds
public import Proofs.q_expansion_conjecture_2
public import Proofs.prime_splitting_existence
public import Proofs.gl2_subgroup_dichotomy_3

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



def fixed_point_mod_prime_ideal {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ l) < 1

structure axiom_bundle_for_modular_invariant_program : Prop where
  kronecker : sl2z_action_and_coefficient_expansion
  root_bound_axiom : valuation_root_bound_valuation_height_bounds_5
  lattice_approx_conj : lattice_approximation_conjecture
  trace_zero_conj_prop : trace_zero_conjugation_property
  pocklington_condition : pocklington_polynomial_condition
  symmetric : sl2_action_polynomial_identity
  q_expansion_valuation_bounds : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3
  q_expansion_val : vector_q_expansion_conjecture_valuation_height_bounds_5_3
  separation : distinct_j_invariants_and_beta_pair
  linear : matrix_factorization_finite_set
  fiber_cardinality_bound_weierstrass_curve_lattice_embedding : j_invariant_surjective_equiv
  index_indicator : j_invariant_ramification_order_valuation_height_bounds_5_2
  j_invariant_ratio : j_equals_analytic_j_valuation_height_bounds_5
  theta_covariance : theta_modular_covariance
  beta_seq_height_bound_5 : existence_of_beta_sequence_valuation_height_bounds_5
  galois_compat : galois_compatibility_of_beta_valuation_height_bounds_5
  theta_cubic_id : eisenstein_relations

end valuation_height_bounds_3
