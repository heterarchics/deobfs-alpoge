import Proofs.existential_witness_extraction
import Proofs.diophantine_approximation_bounds_3
import Proofs.integral_closure_basis
import Proofs.lie_adjugation_intertwining_3
import Proofs.holomorphic_inverse_norm_bound
import Proofs.bounded_height_approximation
import Proofs.smoothness_elimination_density

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_approximation_properties_2
open almost_complex_lattice_automorphic gl_scaling_invariance Matrix
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling)
def trivial_prop_to_predicate {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (n b : ℕ)

def bounded_approximation_property_bounded_approximation_properties_2 : Prop := ∀ n R, growth_param_conditions R → n ≤ R → ∃ c ≤ A 9 R, apply_to_n n c
def factorial_divisibility_property : Prop := ∀ n, extract_witness_from_existential_bounded_field_degree_framework (fun h : lie_adjugation_intertwining.bounded_integer_separation_property_lie_adjugation_intertwining_2 => h n) (n.factorial * (n + 1) ^ (n + 1)).factorial
def quadratic_bound_property_bounded_approximation_properties_2 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, extract_witness_from_existential_bounded_field_degree_framework (fun h => lie_adjugation_intertwining.approximation_data_existence_2.minimizing_polynomial_existence h D) (2 * D.n ^ 2)
def prime_power_invariance : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (r₀ : ℕ) [Fact r₀.Prime], ∀ γ ∈ D.tag_of 3, ∀ y, uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ (multiplicative_action_instance γ y)
def bounded_integer_vector_property_bounded_approximation_properties_2 : Prop := ∃ t : vec_2 D.n ℤ, (∀ i, |t i| ≤ b) ∧ extract_witness_from_existential_bounded_field_degree_framework (fun h : transfer_structure_congruence.exists_norm_bounding_vector => h D) t
def polynomial_set_property : Prop := ∃ (c : ℝ) (PP : Finset (gl_int D.n)), extract_witness_from_exists_bounded_complexity_and_field_extension (fun h : almost_complex_lattice_automorphic.self_referential_property => h D) c PP ∧ PP.card ≤ b ∧ ∀ P ∈ PP,
  extract_witness_from_existential_bounded_field_degree_framework (fun h : almost_complex_lattice_automorphic.def_integral_approximation_bound ∧ 0 < c => h.1 D P c h.2) b ∧ ∀ P' ∈ PP, extract_witness_from_existential_bounded_field_degree_framework (fun h : transfer_structure_congruence.existence_of_special_jets ∧ 0 < c => h.1 D P P' c h.2) b
def matrix_entry_bound_bounded_approximation_properties_2_2 : Prop := ∀ U y N v, D.compatible_tau_lie U y → D.projection_structure_step_filtration_projection U N v → ∀ i j, |(v i j : ℝ)| ≤ N * diophantine_approximation_and_covering.filter_add_step b y
def phi_T_existence (c : group_action_analytic_solution.chart_data_structure D) : Prop := ∃ Φ T, extract_witness_from_exists_bounded_complexity_and_field_extension (fun h : extract_witness_from_exists_bounded_complexity_and_field_extension (fun _ : True => lie_adjugation_intertwining.analytic_with_poly_derivatives.antitone_relation_membership c) Φ T => h) (b : ℝ)⁻¹ b
variable (F : ℕ → ℕ)
def bounded_vector_congruence_condition := diophantine_approximation_and_covering.uniform_property_wrapper F fun D _ b => bounded_integer_vector_property_bounded_approximation_properties_2 D b
def polynomial_set_condition := diophantine_approximation_and_covering.uniform_property_wrapper F fun D _ => polynomial_set_property D
def matrix_bound_condition := diophantine_approximation_and_covering.uniform_property_wrapper F fun D _ => matrix_entry_bound_bounded_approximation_properties_2_2 D
def phi_T_universal_condition := diophantine_approximation_and_covering.uniform_property_wrapper F fun D R b => ∀ c : group_action_analytic_solution.chart_data_structure D, diophantine_approximation_and_covering.matrix_inverse_data D R c → phi_T_existence D b c
def decomposition_existence_statement : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∃ (ι : Type) (_ : Fintype ι) (E : ι → data_bundle_almost_complex_lattice_automorphic) (α : ∀ j, lie_adjugation_intertwining.compatible_embedding_structure D (E j)) (β : ∀ j, lie_adjugation_intertwining.compatible_embedding_structure (E j) D),
  Fintype.card ι ≤ F R ∧ (∀ j, D.Hom (E j) (α j) ∧ basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition (F R) (E j) ∧ neighborhood_structure (F R) (α j) ∧ neighborhood_structure (F R) (β j) ∧ ∃ U₀, basis_existence_decomposition.good_subspace_with_prime_rank (F R) (E j) U₀ ∧
    ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, almost_complex_lattice_automorphic.E.valuation_det_bounds D U y → Minimal (fun V => D.stewart_theorem_identity V y ∧ V ≠ ⊥) U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a

def rational_submodule_bound := diophantine_approximation_and_covering.uniform_property_wrapper F fun D _ b => ∃ y k, (S.C D).monotone_predicate_le k y ∧ (S.C D).bounded_growth_embeddings k y b ∧ Module.finrank ℚ k ≤ b
def bounded_congruence_existence := diophantine_approximation_and_covering.uniform_property_wrapper F fun D _ b => ∃ c ≤ b, extract_witness_from_existential_bounded_field_degree_framework (fun h : lie_adjugation_intertwining.homogeneous_polynomial_vanishing_lie_adjugation_intertwining S => h D) c
def existence_of_nonzero_scaling_with_bound_galois_descent_iterated_bounds {r : ℕ} (z : vec_2 D.n ℝ → Fin r → ℂ) : Prop := ∀ w Δ, W.embedding_data_automorphic_transfer_framework D 3 w z Δ → W.definable_by_bounded_degree_polynomials D 3 w ((S.C D).θ 3) z →
  ∃ (ρ : ℂ) (d : ℕ), ∃ k ≤ b, ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ W.paired_relation_structure D.X b d k w (fun x => ρ • z x) ((S.C D).θ 3)
def condition_a_holds_bounded_approximation_properties_2 : Prop := ∃ c ≤ b, ∃ r z, trivial_prop_to_predicate (fun h : matrix_determinant_diophantine_approximation.parametric_transfer_property S ∧ matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2 n) c r z ∧ existence_of_nonzero_scaling_with_bound_galois_descent_iterated_bounds S D b (z D 3)
def condition_b_holds : Prop := ∃ c ≤ b, ∃ r z, trivial_prop_to_predicate (fun h : smoothness_elimination_density.parametric_transfer_property S ∧ matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2 n) c r z ∧ existence_of_nonzero_scaling_with_bound_galois_descent_iterated_bounds S D b (z D 3)

variable {D}
def nat_le_mul_bound (c p E : ℕ) (t : vec_2 D.n ℤ) (γ : ℕ → sq_matrix D.n ℤ) (w : ℕ → gl_int D.n) (𝔱 : nat_le_mul_class D.n) : Prop := c < p ∧
  ∀ (N : ℕ) (g : sq_matrix D.n ℚ), frobenius_lift_framework.OpSubgroupStructure p N → c.factorial ∣ N → D.Hom D g → g *ᵥ cast_vec_int_to_rat t = cast_vec_int_to_rat t → is_clearable_by_scaling N g → (∃ A, map_int_to_rat (γ (N ^ 2)) * g = g * map_int_to_rat A) →
    Set.encard {Λ : Set (sq_matrix D.n ℚ) | ∃ (s : sq_matrix D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ is_clearable_by_scaling d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * map_int_to_rat (w (N ^ 2))⁻¹.1 * g * map_int_to_rat A}} ≤ E
def membership_and_invariance_condition (p : ℕ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (y x : vec_2 D.n ℝ) (w : ℕ → gl_int D.n) (𝔱 : nat_le_mul_class D.n) : Prop :=
  x ∈ D.shifted_set U y ∧ 𝔱 ≤ U ∧ (∀ M, frobenius_lift_framework.OpSubgroupStructure p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, map_int_to_rat (w M).1 *ᵥ a ∈ U) ∧ True
def Sub (c p E : ℕ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (y x : vec_2 D.n ℝ) (γ : ℕ → sq_matrix D.n ℤ) (w : ℕ → gl_int D.n) (𝔱 : nat_le_mul_class D.n) : Prop :=
  nat_le_mul_bound c p E t γ w 𝔱 ∧ membership_and_invariance_condition p U t y x w 𝔱
end fast_growing_bounds_algebraic.bounded_approximation_properties_2
