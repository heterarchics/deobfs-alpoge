import Proofs.parametrized_independent_family
import Proofs.approximation_data_valuation
import Proofs.diophantine_approximation_bounds_3

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic analytic_diophantine_approximation Filter

def evaluation_dense_subset {s r : ℕ} (ζ : V s) (b : ℕ) (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, is_algebraic_relation ζ b Q → (eval p Q = 0 ↔ eval p' Q = 0)) → p' ∈ S
def composed_polynomial_evaluation {D : data_bundle_almost_complex_lattice_automorphic} (c : group_action_analytic_solution.chart_data_structure D) {r : ℕ} (θ : vec_2 D.n ℝ → V r) (k : ℕ) (y : vec_2 D.n ℝ) (J : Fin (c.N + 1) → Fin r) : ℂ :=
  transfer_structure_congruence.taylor_determinant c (fun i x => θ x (J i)) y ^ k
def approx_condition_D (D : data_bundle_almost_complex_lattice_automorphic) (e Ψ : sq_matrix D.n ℂ) : Prop := e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.embed_right_real D.y₀ = 0 ∧
  Ψ * ((transpose_relation D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.filter_add_step D.y₀)) = 1
structure monotone_predicate_le {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (K : galois_descent_framework.matrix_inverse_data D) (M : ℕ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop where
  sz : growth_param_conditions b ∧ choice_admissibility D.L b ∧ OpSubgroupStructure M b ∧ C.r 3 ≤ b ∧ C.r M ≤ b ∧ bounded_chart_structure D K b
  wr : ∃ k ≤ b, good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k ∧ ∃ (t : ℂ) (Q : _ → MvPolynomial _ ℂ), 1 ≤ b * ‖t‖ ∧ ∀ J,
    (Q J).IsHomogeneous (k * (K.N + 1) + 1) ∧ is_algebraic_relation ζ b (Q J) ∧ ∀ y ∈ D.X, composed_polynomial_evaluation K.tochart_data_structure (C.θ 3) k y J = t * eval (C.θ 3 y) (Q J)
  ar : diophantine_approximation_and_covering.coordinate_norm_bounds b C ∧ diophantine_approximation_and_covering.exp_decay_bound_diophantine_approximation_and_covering b C
  co : ∀ γ ∈ D.tag_of 3, ∃ t, pure_shimura_bounds_composite_structure b t ∧ t⁻¹ * γ ∈ D.tag_of M
  to_onnf_abbrev : evaluation_dense_subset ζ b {p | ∃ u u', pair_in_scaled_fiber_product D.X (C.θ 3) (C.θ M) (u, u') ∧ p = Fin.append u u'}

def transfer_principle_theta_series_lie_algebra : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, prime_power_vanishing D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ 65536 * prime_power_vanishing D y (D.pm y *ᵥ e)
def idempotent_exists : Prop := ∀ D, ∃ e Ψ, approx_condition_D D e Ψ
def main_approximation_implication_approximation_data_main : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) K M s (ζ : V s) b b', monotone_predicate_le C K M ζ b → A 3 b ≤ b' → good_data_structure_padic_valuation_ring D M (C.θ M) ζ b'
def main_existence_statement_approximation_data_main : Prop := ∀ R, growth_param_conditions R → ∃ (ζ : ℂ) (N : ℕ), vanishing_ideal_cone_geometry (A 1 R) ζ ∧ 0 < N ∧ N ≤ A 2 R ∧
  (∀ r (P : MvPolynomial (Fin r) ℂ), analytic_path_structure R P → is_algebraic_relation ![ζ] (A 2 R) ((N : ℂ) • P)) ∧ ∀ r (S : Set (V r)), complex_invariance R (· ∈ S) → evaluation_dense_subset ![ζ] (A 3 R) S
def norm_lower_bound_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (c : group_action_analytic_solution.chart_data_structure D) R b k (t : ℂ) (Q : _ → MvPolynomial _ ℂ), growth_param_conditions R → R ≤ b → C.r 3 ≤ b → k ≤ b →
  ‖D.y₀‖ ≤ R → coordinate_integrality ℂ R c.B → ‖C.θ 3 D.y₀‖ = 1 → diophantine_approximation_and_covering.jacobian_determinant_bound_diophantine_approximation_and_covering R b C → diophantine_approximation_and_covering.weight_exponential_lower_bound b C →
  (∀ J, analytic_path_structure b (Q J) ∧ composed_polynomial_evaluation c (C.θ 3) k D.y₀ J = t * eval (C.θ 3 D.y₀) (Q J)) → 1 ≤ A 6 b * ‖t‖
def divisibility_existence_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M, 0 < M → 3 ∣ M → ∃ K s ζ b, monotone_predicate_le C K M (s := s) ζ b

variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def parametric_scheme (P : ∀ D : data_bundle_almost_complex_lattice_automorphic, D.galois_descent_data_approximation_admissibility → ℕ → ℕ → Prop) : Prop := ∀ D M R, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure M R → P D (S.C D) M R
def valuation_pair_statement : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → irreducible_triple_structure.good_bound_structure_approximation_hypotheses_valuation_definitions F D R ∧ irreducible_triple_structure.compatibility_condition_extension_data_boundedness F D (irreducible_triple_structure.good_eta_pair D) R
def main_axiom_system : Prop := parametric_scheme S fun D C M R => irreducible_triple_structure.Val F D R (C.θ M)
def coefficient_bound_instance : Prop := parametric_scheme S fun D C M R => ∀ (c : group_action_analytic_solution.chart_data_structure D), ∀ k ≤ R, galois_descent_framework.cartan_matrix_condition M k (C.θ M) →
  irreducible_triple_structure.transcendence_period_bounds D (vanishing_ideal_cone_geometry (F R)) (k * (c.N + 1) + 1) (C.θ M) (composed_polynomial_evaluation c (C.θ M) k)
def joint_property_prop : Prop := parametric_scheme S fun _ C M R => ∃ K ζ, vanishing_ideal_cone_geometry (F R) ζ ∧ ∃ b ≤ F R, monotone_predicate_le C K M ![ζ] b
def valuation_implication : Prop := fast_growing_structure F → uniform_filtration_lift_structure F S → main_axiom_system (iterate_99 F) S
def coefficient_bound_implication : Prop := fast_growing_structure F → uniform_filtration_lift_structure F S → irreducible_triple_structure.jacobian_determinant_bound_group_action_analytic_solution F → valuation_pair_statement F → main_axiom_system F S → coefficient_bound_instance (iterate_99 (iterate_99 F)) S
def main_convergence_implication : Prop := transfer_principle_theta_series_lie_algebra → idempotent_exists → fast_growing_structure F → diophantine_approximation_and_covering.analytic_equivalence_bound_instance F → diophantine_approximation_and_covering.domain_topology_conditions F → main_statement_univ (iterate_99 F)
def decomposition_implies_main_goals : Prop := main_existence_statement_approximation_data_main → norm_lower_bound_statement → fast_growing_structure F → uniform_filtration_lift_structure F S → coefficient_bound_instance F S → main_statement_univ F → self_referential_property F → diophantine_approximation_and_covering.frame_determinant_bounded F S → diophantine_approximation_and_covering.trivial_function_construction F S → diophantine_approximation_and_covering.transfer_data_property F S → diophantine_approximation_and_covering.shifted_family F S → joint_property_prop (iterate_99 F) S
def final_property_implication : Prop := analytic_diophantine_approximation.goal_g → specific_iteration_function_exists → main_approximation_implication_approximation_data_main → fast_growing_extends_ackermann F → (∀ D, is_constructible_curve (S.C D)) → main_statement_univ F → joint_property_prop F S → self_referential_property F → existence_of_period_map (iterate_99 F)
def main_implication_chain_analytic_diophantine_approximation : Prop := analytic_diophantine_approximation.goal_g → existence_of_iteration_function → main_approximation_implication_approximation_data_main → eventually_good_tower_exists → divisibility_existence_statement → fast_growing_bounds_algebraic.F.existence_positive_bound → almost_complex_lattice_automorphic.def_integral_approximation_bound → divisibility_eventual_property

end fast_growing_bounds_algebraic.approximation_data_main
