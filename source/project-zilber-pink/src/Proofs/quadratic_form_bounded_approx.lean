import Proofs.fast_growing_bounds_2
import Proofs.admissible_action_growth
import Proofs.abelian_scheme_isogeny
import Proofs.iterated_derivative_taylor
import Proofs.subvariety_filtration
import Proofs.approximation_growth_bounds
import Proofs.transcendence_approximation
import Proofs.matrix_quadratic_bounds_2
import Proofs.lie_algebra_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B
open Matrix almost_complex_lattice_automorphic MvPolynomial
open automorphic_forms_lie_algebra (group_action_separation_structure)
open matrix_quadratic_form_bounds (triplet_structure matrix_over Lie separating_model_data symm_implies rational_theta_series lift_matrix_invariance approx_mod_integer valid_params_probabilistic_independence_bounds hermite_reduction_conditions filtration_pair good_sequence_properties all_valid_partitions_finset)
open approximation_growth_bounds (growth_param_conditions E complex_structure_matrix bounded_degree_cut)
open approximation_growth_bounds.U (Sub good_pair_relation OpSubgroupStructure bounded_subvariety_property)
open matrix_determinant_diophantine_approximation (transfer_structure_embedding_tower_proportionality section_retraction_structure theta_transformation_determinant_condition)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {g m : ℕ} (c : group_action_separation_structure D.L D.y₀ g m) (τ : vec_2 D.n ℝ → triplet_structure g)
def witt_congruence_pair (D : data_bundle_almost_complex_lattice_automorphic) (R : ℕ) : Prop := growth_param_conditions R ∧ choice_admissibility D.L R ∧ ∃ y ∈ D.X, ∀ i, |y i| ≤ R
def morphism_data_spectral_diophantine_framework : Prop := ∀ x ∈ D.X, c.morphism_compatibility_structure (τ x) x
def lattice_matching_encoding (q : ℕ) : Prop := ∀ y ∈ D.X, ∀ v ∈ D.pp y, (c.t_pow_r_eq ℝ v ^ 2).trace = q * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v)
def toroidal_decomposition_data (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (u : Fin D.n → vec_2 D.n ℚ) : Prop := y ∈ D.X ∧ (∀ k l, ad D.L ℚ (u k) *ᵥ u l = 0) ∧
  y ∈ Submodule.span ℝ (Set.range fun k => int_to_rat_coe (u k))
def gamma_delta_compatibility (γ : gl_int D.n) (δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) : Prop := γ ∈ D.tag_of 3 ∧ ∀ x ∈ D.X, τ (multiplicative_action_instance γ x) = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ x)
def transfer_structure_linear_algebra_transfer (M : ℕ) (Λ : Subgroup (gl_int D.n)) : Prop := (∀ γ, γ ∈ Λ ↔ ∃ δ ∈ lift_matrix_invariance g M, gamma_delta_compatibility τ γ δ) ∧
  ∀ δ ∈ lift_matrix_invariance g M, ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ x) → ∃ γ, gamma_delta_compatibility τ γ δ
def int_to_real_matrix_map (D : data_bundle_almost_complex_lattice_automorphic) (f : period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) : Set (vec_2 D.n ℝ) := {x ∈ D.X | ∀ B, matrix_factorization_of_submodule D.L D.y₀ x B → f B = 0}
def bounded_inverse_approximation (g R : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ c⁻¹ ≤ R ∧ ∀ σ ∈ symm_implies g, ∃ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, hermite_reduction_conditions c (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 σ)
def approximation_structure_probabilistic_independence_bounds {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (Δ : ℕ) : Prop := ∀ (U : Submodule ℂ (κ → ℂ)) (F P : Finset A),
  (∀ x ∈ X, θ x ∈ U → ∃ y ∈ F, y ∈ X ∧ valid_params_probabilistic_independence_bounds (θ y) (θ x)) →
  (∀ x ∈ P, x ∈ X ∧ θ x ∈ U ∧ ∀ x' ∈ P, valid_params_probabilistic_independence_bounds (θ x) (θ x') → x = x') → P.card ≤ Δ
def bounded_prime_predicate (M a : ℕ) (S V : Set (triplet_structure g)) : Prop := matrix_quadratic_form_bounds.ring_like_structure_on_relation (matrix_quadratic_form_bounds.unrestricted_homogeneous_eval_set M) V ∧ ∀ Y, Sub M Y → Y ⊆ S → ¬ Y ⊆ V →
  ∃ Θ, complex_structure_matrix Set.univ a Θ ∧ (∃ σ ∈ Y, eval (rational_theta_series M σ) Θ ≠ 0) ∧ ∀ σ ∈ Y ∩ V, eval (rational_theta_series M σ) Θ = 0
def finite_bounded_covering (M ω : ℕ) (V : Set (triplet_structure g)) : Prop := {W | good_pair_relation M V W}.Finite ∧ {W | good_pair_relation M V W}.ncard ≤ ω ∧
  ∀ W, good_pair_relation M V W → bounded_degree_cut Set.univ M ω W
end
def simplified_uniform_bound (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) {g m : ℕ}, group_action_separation_structure D.L D.y₀ g m → ℕ → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) g m (c : group_action_separation_structure D.L D.y₀ g m) R, witt_congruence_pair D R → coefficients_bounded_by_fast_growing_bounds_algebraic c R → P D c R

def bounded_coefficient_growth : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), growth_param_conditions R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, rational_bounded_by R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, rational_bounded_by (E 1 R) (G i j)
def refinement_existence : Prop := ∀ D R, witt_congruence_pair D R → ∃ y u, toroidal_decomposition_data D y u ∧ ∀ k i, rational_bounded_by (E 5 R) (u k i)
def hypotheses_chain_d_implies_full_conclusion : Prop := bounded_coefficient_growth → refinement_existence
def bounded_approximation_scheme : Prop := simplified_uniform_bound fun D _ _ _ R => ∃ g m, ∃ (c : group_action_separation_structure D.L D.y₀ g m) (q : ℕ), 0 < q ∧ q ≤ E 8 R ∧ coefficients_bounded_by_fast_growing_bounds_algebraic c (E 8 R) ∧ lattice_matching_encoding c q
def decomposition_implies_approximation_monotonicity_growth_bounds : Prop := bounded_coefficient_growth → refinement_existence → bounded_approximation_scheme
def bounded_evaluation_scheme : Prop := simplified_uniform_bound fun D _ _ c R => ∀ q τ, 0 < q → lattice_matching_encoding c q → morphism_data_spectral_diophantine_framework c τ → ∃ B ≤ E 3 R, transfer_structure_embedding_tower_proportionality D 1 c.ρ τ B q
def pseudoinverse_implies_evaluation : Prop := bounded_coefficient_growth → bounded_evaluation_scheme
def nullstellensatz_closure : Prop := simplified_uniform_bound fun _ g _ c R => ∃ N ≤ E 16 R, matrix_quadratic_form_bounds.valuation_divisibility_property_bounded_integer_matrix_constructions (c.h_lift_zmod : Set (matrix_over g ℚ)) N
def uniqueness_via_bilinear_form : Prop := simplified_uniform_bound fun D g _ c R => bounded_inverse_approximation g R → ∀ τ, morphism_data_spectral_diophantine_framework c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, approx_mod_integer N δ.1 1 →
  ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ x) → ∃ γ, gamma_delta_compatibility τ γ δ
def main_implication_chain_monotonicity_growth_bounds : Prop := bounded_coefficient_growth → nullstellensatz_closure → approximation_growth_bounds.analytic_bound_hypothesis → uniqueness_via_bilinear_form
def lie_ideal_nerette_bound : Prop := ∀ D g r τ (B q N R : ℕ) Λ, witt_congruence_pair D R → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → bounded_inverse_approximation g R → g ≤ R → B ≤ R → q ≤ R → 0 < N → N ≤ R →
  (∀ γ ∈ Λ, preserves_structure D.L D.y₀ γ) → (∀ γ δ, approx_mod_integer N δ.1 1 → gamma_delta_compatibility τ γ δ → γ ∈ Λ) → witt_eval2_map_commute D.L D.y₀ Λ (E 12 R)

def existence_of_special_jacobian : Prop := ∀ D g r τ (B q : ℕ) y u, transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → toroidal_decomposition_data D y u → ∃ 𝒥, section_retraction_structure D 1 τ (2 * q) 1 𝒥
def bounded_fiber_membership : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → theta_transformation_determinant_condition g M (8 * M ^ 2 * (Fintype.card (separating_model_data g M)).factorial) ∧
  ∀ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, approx_mod_integer (2 * M ^ 2) δ.1 1 → δ ∈ lift_matrix_invariance g M
def submodule_correspondence_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ Γ ≤ D.tag_of 1, ∀ k Z, (∃ f, modular_form_structure D.L D.y₀ Γ k f ∧ Z = int_to_real_matrix_map D f) ↔
  ∃ f, D.smooth_decay_condition f ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers.hensel_structure D Γ k f ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D k f ∧ Z = {x ∈ D.X | f x = 0}
def configuration_property_quantifier (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) {g m : ℕ}, group_action_separation_structure D.L D.y₀ g m → (vec_2 D.n ℝ → triplet_structure g) → ℕ → Subgroup (gl_int D.n) → ℕ → ℕ → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) g m (c : group_action_separation_structure D.L D.y₀ g m) τ M 𝒯 Λ p b 𝒥, morphism_data_spectral_diophantine_framework c τ → filtration_pair g M 𝒯 → 3 ∣ M → transfer_structure_linear_algebra_transfer τ M Λ → 0 < p → 0 < b → Even b →
    theta_transformation_determinant_condition g M b → section_retraction_structure D 1 τ p 1 𝒥 → P D c τ M Λ p b
def auxiliary_prop_c : Prop := configuration_property_quantifier fun D g _ _ τ M Λ p b => ∀ ω W, bounded_degree_cut Set.univ M ω W → involutive_structure D.L D.y₀ Λ (p * b * (ω + 4 ^ g)) {x ∈ D.X | τ x ∈ W}
def zero_set_implies_vanishing : Prop := submodule_correspondence_property → auxiliary_prop_c
def polynomial_zero_set_factorization : Prop := configuration_property_quantifier fun D _ _ c τ M Λ _ b => ∀ k f, modular_form_structure D.L D.y₀ Λ k f →
  ∃ u, automorphic_forms.bounded_eigenfunction_condition (matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod) M (2 * b * k) u ∧ ∀ x ∈ D.X, u (τ x) = 0 ↔ x ∈ int_to_real_matrix_map D f
def zero_set_implies_polynomial_factorization_monotonicity_growth_bounds_2 : Prop := submodule_correspondence_property → polynomial_zero_set_factorization

def pushout_property : Prop := ∀ g M b₀ b₁ b N (𝔥 : Lie g) σ, approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M b₀ → approximation_growth_bounds.parametrization_conditions g M b₁ → b₀ ≤ b → b₁ ≤ b →
  approximation_growth_bounds.lie_lattice_approximation_property g (1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g) b → good_sequence_properties 𝔥 σ → matrix_quadratic_form_bounds.valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N → N ≤ b → approximation_structure_probabilistic_independence_bounds (matrix_quadratic_form_bounds.h_omega_set 𝔥) (rational_theta_series M) (E 2 b)
def product_bound_implication : Prop := approximation_growth_bounds.degree_bound_closure_properties_approximation_growth_bounds → transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2 → pushout_property
def master_axioms : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (h : MvPolynomial κ ℂ) Δ, (∃ x ∈ X, eval (θ x) h ≠ 0) →
  approximation_structure_probabilistic_independence_bounds X θ Δ → let G := fun b (u : A → ℂ) => good_tuple_structure_polynomial_representation_and_determinant_solvers.small_nats_distinct_mod_p_private (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) X
  let Ok := fun b (u : A → ℂ) => (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ b * u x) ∧
    (∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ b) ∧ (vanishingIdeal ℂ (G b u)).IsPrime ∧
    ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (G b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ G b u
  ∃ (d : ℕ) (S : Matrix (Fin d) κ ℂ), (∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ X, eval (S *ᵥ θ x) P = 0) → P = 0) ∧
    ∀ b u, Ok b u → ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧ Q.natDegree ≤ Δ ∧
      (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ X, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
def def_main_implication_chain : Prop := Z.integral_dependence_bounded_ratio → master_axioms
def main_covering_property : Prop := ∀ g M (𝔥 : Lie g) σ Δ, OpSubgroupStructure g M → good_sequence_properties 𝔥 σ → approximation_structure_probabilistic_independence_bounds (matrix_quadratic_form_bounds.h_omega_set 𝔥) (rational_theta_series M) Δ →
  let S := matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.h_omega_set 𝔥)
  (∃ Z, bounded_degree_cut Set.univ M Δ Z ∧ good_pair_relation M Z S) ∧ ∀ b u, automorphic_forms.bounded_eigenfunction_condition (matrix_quadratic_form_bounds.h_omega_set 𝔥) M b u →
    bounded_prime_predicate M (Δ * b) S (matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) {σ ∈ matrix_quadratic_form_bounds.h_omega_set 𝔥 | u σ = 0})
def implies_main_covering : Prop := master_axioms → main_covering_property
def divisibility_covering_bound : Prop := ∀ g M, 0 < M → approximation_growth_bounds.tag_of g ∣ M → OpSubgroupStructure g M ∧ approximation_growth_bounds.parametrization_conditions g M (E 23 M) ∧
  ∀ δ (V : Set (triplet_structure g)), bounded_degree_cut Set.univ M δ V → finite_bounded_covering M (ack 8 (δ + M + 3)) V
def iterate_covering_property : Prop := ∀ g M a (C : ℕ → ℕ) (S V : Set (triplet_structure g)), OpSubgroupStructure g M → Monotone C → (∀ x, x ≤ C x) →
  (∀ δ (V : Set (triplet_structure g)), bounded_degree_cut Set.univ M δ V → finite_bounded_covering M (C δ) V) → Sub M S → bounded_degree_cut Set.univ M a S → V ⊆ S → bounded_prime_predicate M a S V →
    finite_bounded_covering M (C^[g ^ 2 + 2] a ^ (g ^ 2 + 2)) V

def transfer_bounded_covering : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) g m (c : group_action_separation_structure D.L D.y₀ g m) τ M Λ (a w F : ℕ → ℕ), morphism_data_spectral_diophantine_framework c τ → OpSubgroupStructure g M → transfer_structure_linear_algebra_transfer τ M Λ → Monotone a →
  (∀ x, x ≤ w x) → (∀ ω W, bounded_degree_cut Set.univ M ω W → involutive_structure D.L D.y₀ Λ (w ω) {x ∈ D.X | τ x ∈ W}) →
  (∀ k f, modular_form_structure D.L D.y₀ Λ k f → bounded_prime_predicate M (a k) (matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod)) (matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (τ '' int_to_real_matrix_map D f))) →
  (∀ δ, ∀ V ⊆ matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod), bounded_prime_predicate M (a δ) (matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod)) V → finite_bounded_covering M (F δ) V) →
    bounded_finiteness_of_irreducible_components D.L D.y₀ Λ fun δ => w (F δ)
def efficient_domain_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ, galois_scheme_definitions D.L D.y₀ Γ → matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 D.X (good_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_form D Γ) ∧ structural_properties D.L D.y₀ Γ
def normal_subgroup_invariance : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (Γ₀ Λ : Subgroup (gl_int D.n)) i δ V, witt_eval2_map_commute D.L D.y₀ Γ₀ i → Γ₀ ≤ Λ → Λ ≤ D.tag_of 1 →
  (∀ γ ∈ Λ, ∀ β ∈ Γ₀, γ * β * γ⁻¹ ∈ Γ₀) → involutive_structure D.L D.y₀ Γ₀ δ V →
    (∀ γ ∈ Λ, involutive_structure D.L D.y₀ Γ₀ δ (multiplicative_action_instance γ '' V)) ∧ involutive_structure D.L D.y₀ Λ (i ^ 2 * δ) (jet_universe_contains_special_set Λ V)
def refined_iterate_covering : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Λ Γ R (C : ℕ → ℕ), growth_param_conditions R → witt_eval2_map_commute D.L D.y₀ Λ R → witt_eval2_map_commute D.L D.y₀ Γ R → Monotone C →
  bounded_finiteness_of_irreducible_components D.L D.y₀ Λ C → bounded_finiteness_of_irreducible_components D.L D.y₀ Γ fun δ => E 1 (C (E 1 (δ + R)) + R)
def implies_subgroup_covering : Prop := efficient_domain_existence → normal_subgroup_invariance → refined_iterate_covering
def goal_g : Prop := refinement_existence → bounded_approximation_scheme → bounded_evaluation_scheme → nullstellensatz_closure → uniqueness_via_bilinear_form → lie_ideal_nerette_bound → existence_of_special_jacobian → bounded_fiber_membership → auxiliary_prop_c → polynomial_zero_set_factorization → pushout_property → main_covering_property → divisibility_covering_bound → iterate_covering_property → transfer_bounded_covering → refined_iterate_covering →
  approximation_growth_bounds.base_data_existence_prop → approximation_growth_bounds.analytic_bound_hypothesis → main_growth_bound_statement_fast_growing_bounds_algebraic

end fast_growing_bounds_algebraic.B
