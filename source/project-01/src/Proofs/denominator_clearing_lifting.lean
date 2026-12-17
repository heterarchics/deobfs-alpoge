import Proofs.admissible_submodule_convergence
import Proofs.constructible_curve_infimum

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.G
open almost_complex_lattice_automorphic

def dual_lattice_covering_bound : Prop := ∀ (D : flatness_data) R, growth_param_conditions R → choice_admissibility D.L R → ∀ U y X, D.good_sequence_properties U y → D.ex_mem_degree_sum U y ≤ D.sd y → transfer_structure_congruence.bounded_rational_submodule U X →
  transfer_structure_congruence.bounded_rational_submodule (D.minimal_sub_object y) ((X + 2) ^ A 9 R)
def ring_equiv_preservation_property : Prop := transfer_structure_congruence.holds_for_all_fields fun D D' E e => ∀ R, growth_param_conditions R → E.n ≤ R → ∀ (G : rational_submodule E.n) (X : ℕ), transfer_structure_congruence.bounded_rational_submodule G X → (∀ b, transfer_structure_congruence.probability_x e 0 b ∈ G → b = 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ A 9 R ∧ ∀ (a : vec_2 D.n ℤ) (b : vec_2 D'.n ℚ), transfer_structure_congruence.probability_x e (mv_poly_zero_coeff a) b ∈ G → ∃ t, (N : ℚ) • b = mv_poly_zero_coeff t
def jacobian_transfer_property : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, ∀ J' ∈ affine_set L J, ∀ M R r (θ' : Fin r → dual_basis_structure_galois_valuation_descent L J' → ℂ) ζ k,
  cone_data_transcendence_cone_existence L J' θ' M R ζ → integral_finite_representative_set L J' θ' M ζ k → ∃ θ : Fin r → dual_basis_structure_galois_valuation_descent L J → ℂ, cone_data_transcendence_cone_existence L J θ M R ζ ∧ integral_finite_representative_set L J θ M ζ k
def final_contradiction : Prop := fast_growing_bounds_algebraic.F.spec_condition_for_adjoined → fast_growing_bounds_algebraic.F.reduction_exists → dual_lattice_covering_bound → ring_equiv_preservation_property → jacobian_transfer_property → ∀ F, sufficient_hypotheses_structure F → base_iteration_existence F → galois_automorphisms_alg_closure

end fast_growing_bounds_algebraic.G
