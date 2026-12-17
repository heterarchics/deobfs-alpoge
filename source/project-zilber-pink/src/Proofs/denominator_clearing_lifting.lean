import Proofs.admissible_submodule_convergence
import Proofs.constructible_curve_infimum

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.G
open almost_complex_lattice_automorphic

def prop_diophantine_approximation_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R, growth_param_conditions R → choice_admissibility D.L R → ∀ U y X, D.good_sequence_properties U y → D.product_height U y ≤ D.sd y → transfer_structure_congruence.bounded_rational_submodule U X →
  transfer_structure_congruence.bounded_rational_submodule (D.minimal_sub_object y) ((X + 2) ^ A 9 R)
def evaluation_range_property : Prop := transfer_structure_congruence.property_holds_on_set fun D D' E e => ∀ R, growth_param_conditions R → E.n ≤ R → ∀ (G : nat_le_mul_class E.n) (X : ℕ), transfer_structure_congruence.bounded_rational_submodule G X → (∀ b, transfer_structure_congruence.probability_x e 0 b ∈ G → b = 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ A 9 R ∧ ∀ (a : vec_2 D.n ℤ) (b : vec_2 D'.n ℚ), transfer_structure_congruence.probability_x e (cast_vec_int_to_rat a) b ∈ G → ∃ t, (N : ℚ) • b = cast_vec_int_to_rat t
def period_axiom : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ J' ∈ affine_set L J, ∀ M R r (θ' : Fin r → period_domain_seminorm_axiom_bundle L J' → ℂ) ζ k,
  presentation_data_descent_data_frobenius_lifting L J' θ' M R ζ → bounded_integral_condition_fast_growing_bounds_algebraic_3 L J' θ' M ζ k → ∃ θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ, presentation_data_descent_data_frobenius_lifting L J θ M R ζ ∧ bounded_integral_condition_fast_growing_bounds_algebraic_3 L J θ M ζ k
def goal_g : Prop := fast_growing_bounds_algebraic.F.spec_condition_for_adjoined → fast_growing_bounds_algebraic.F.reduction_exists → prop_diophantine_approximation_bound → evaluation_range_property → period_axiom → ∀ F, sufficient_hypotheses_structure F → auxiliary_field_reduction F → galois_automorphisms_alg_closure

end fast_growing_bounds_algebraic.G
