import Proofs.diophantine_approximation_property
import Proofs.analytic_fiber_lifting
import Proofs.definable_set_parametrization

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial analytic_homogeneous_polynomial_framework
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open approximation_growth_bounds (definable_set_via_polynomials)

section
variable (D : data_bundle_almost_complex_lattice_automorphic) {r : ℕ} (θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ)
def ad_invariant_submodule_filtration_weight_decomposition (K : Set ℂ) (U : Set (vec_2 D.n ℝ)) : Prop := ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ U, ∃ y' ∈ U,
  (σ ∘ ·) '' span_membership_set D.L D.y₀ θ' {y} = span_membership_set D.L D.y₀ θ' {y'}
def galois_bound_condition (M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop := ∀ Λ, D.tag_of M ≤ Λ → Λ ≤ D.tag_of 1 → ∀ U (w d e : ℕ) (K : IntermediateField ℚ ℂ),
  0 < e → graded_finite_generation d K → involutive_structure D.L D.y₀ Λ w U → ad_invariant_submodule_filtration_weight_decomposition D θ' K U → bounded_separated_set_def D.L D.y₀ Λ θ' K (C w e * (d : ℝ) ^ (1 / (e : ℝ))) ((C w 1 * d : ℝ) ^ κ) U
end
def subfield_integral_element : Prop := ∀ (B κ : Type) (X : Set B) (θ : B → κ → ℂ) (K : Subfield ℂ) δ V, Countable K → definable_set_via_polynomials X θ Set.univ δ V →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, valid_params_probabilistic_independence_bounds (σ ∘ θ y) (θ y')) → definable_set_via_polynomials X θ K δ V
def step_two_vanishing_transfer : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ r θ' Θ k l a (ξ : ℂ) b C infinite_place_coefficient_data, chart_data_structure D (r := r) θ θ' Θ k l a → 16 ≤ b → Fintype.card κ ≤ b → r ≤ b →
  k ≤ b → vanishing_ideal_cone_geometry b ξ → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ξ}) →
  (∀ σ : ℂ ≃+* ℂ, σ ξ = ξ → ∀ y ∈ D.X, ∃ y' ∈ D.X, valid_params_probabilistic_independence_bounds (σ ∘ θ y) (θ y')) → integer_orthogonal_existence D M θ ξ C infinite_place_coefficient_data →
    galois_bound_condition D θ' M (fun w e => iterated_power_tower_bounded_height_finiteness 3 b * (C w (b * e) + C w 1 + 1) ^ b) infinite_place_coefficient_data
def self_referential_minimal_divisor_alt : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M s r θ' ζ b₀ b C C' κ, 0 < M → 3 ∣ M → presentation_data_descent_data_frobenius_lifting D.L D.y₀ (r := r) θ' M s ζ → bounded_group_generation D 1 b₀ →
  (s * M ^ D.n ^ 2).factorial + 2 ^ s * s + (D.n * b₀ + D.n + 1) ^ (s + 1) ≤ b → 0 < κ → galois_bound_condition D θ' M C κ →
  (∀ δ e, b ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e) → j_invariant_height_bound_weierstrass_period_bounds D.L D.y₀ θ' M s ζ C' κ
def approximation_existence_galois_stability_and_bound_framework : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ] r θ θ' Θ k l a b S, chart_data_structure D (κ := κ) (r := r) θ θ' Θ k l a → growth_param_conditions b → Fintype.card κ ≤ b →
  r ≤ b → l ≤ b → (∀ m, analytic_path_structure b (a m)) → complex_invariance b (· ∈ differential_matrix_data D.X θ) → Q.main_hypothesis_structure_hypothesis_chains_and_bounded_existence b D.X θ S → polynomially_definable_set D.L D.y₀ θ' (A 60 b) S
def composition_compatibility : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M Γ, 0 < M → galois_scheme_definitions D.L D.y₀ Γ → ∀ S V W, is_maximal_irreducible_in D.L D.y₀ Γ V W →
  IsLeast {S | schneider_transcendence_height D.L D.y₀ Γ S ∧ W ⊆ S} S → supported_on_finset D.L D.y₀ Γ W (V ∩ jet_universe_contains_special_set (D.tag_of M) S)
def period_axiom : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ J' ∈ affine_set L J, ∀ M R r (θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ) ζ, presentation_data_descent_data_frobenius_lifting L J θ M R ζ →
  ∃ θ' : Fin r → period_domain_seminorm_axiom_bundle L J' → ℂ, presentation_data_descent_data_frobenius_lifting L J' θ' M R ζ ∧ ∀ C k c, j_invariant_height_bound_weierstrass_period_bounds L J' θ' M R ζ C k ∧ least_set_intersection_property_fast_growing_bounds_algebraic L J' θ' M c →
    j_invariant_height_bound_weierstrass_period_bounds L J θ M R ζ C k ∧ least_set_intersection_property_fast_growing_bounds_algebraic L J θ M c
def goal_g : Prop := F.spec_condition_for_adjoined → spec_bounded_covering → product_in_number_field → main_claim_60_from → period_axiom → step_two_vanishing_transfer → self_referential_minimal_divisor_alt → approximation_existence_galois_stability_and_bound_framework → composition_compatibility → ∀ F, sufficient_hypotheses_structure F → self_referential_property F → Q.definable_set_for_groups F → iterative_sequence_structure

end fast_growing_bounds_algebraic.galois_stability_and_bound_framework
