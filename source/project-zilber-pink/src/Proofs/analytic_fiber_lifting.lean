import Proofs.constructible_curve_infimum
import Proofs.bounded_complex_properties
import Proofs.analytic_chart_polynomial_data

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial Filter Topology Metric
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)

def differential_matrix_data {B μ : Type} (X : Set B) (p : B → μ → ℂ) : Set (μ → ℂ) := {x | ∃ y ∈ X, ∃ s : ℂ, s ≠ 0 ∧ x = s • p y}
def cauchy_approximation {κ μ : Type} (a : μ → MvPolynomial κ ℂ) (x : κ → ℂ) : μ → ℂ := fun m => eval x (a m)
section
variable {B κ μ : Type} (X : Set B) (θ : B → κ → ℂ)
def structure_involution_properties (p : B → μ → ℂ) : Prop := ∀ x ∈ X, p x ≠ 0 ∧ ∃ (t : κ) (e : ℕ) (P : κ → MvPolynomial μ ℂ), (∀ i, (P i).IsHomogeneous e) ∧
  eval (p x) (P t) ≠ 0 ∧ ∀ y ∈ X, (∀ i, θ y i * eval (p y) (P t) = θ y t * eval (p y) (P i)) ∧ (eval (p y) (P t) ≠ 0 → θ y t ≠ 0)
def depends_on_finitely_many_coords (K : Set ℂ) (w ω : ℕ) (W : Set B) : Prop := ∀ c : Fin (w + 2) → κ, ∃ Q, Q ≠ 0 ∧ complex_structure_matrix K ω Q ∧ ∀ y ∈ W, eval (θ y ∘ c) Q = 0
end
structure good_function_structure_probabilistic_independence_bounds {κ μ : Type} [Fintype κ] (Y : Set (κ → ℂ)) (Y' : Set (μ → ℂ)) (k : ℕ) (a : μ → MvPolynomial κ ℂ) : Prop where
  hom : ∀ m, (a m).IsHomogeneous k
  im : cauchy_approximation a '' Y = Y'
  inj : ∀ x ∈ Y, ∀ x' ∈ Y, valid_params_probabilistic_independence_bounds (cauchy_approximation a x) (cauchy_approximation a x') → valid_params_probabilistic_independence_bounds x x'
  derivative_injectivity : ∀ x ∈ Y, ∀ w : κ → ℂ, (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * w i = 0) →
    (∀ m, ∑ i, eval x (pderiv i (a m)) * w i = 0) → w = 0
section
variable {N : ℕ} {μ : Type} [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ)
def local_analytic_section_analytic_homogeneous_polynomial_framework : Prop := ∀ v ∈ Ω, ∀ q₀, valid_params_probabilistic_independence_bounds (p v) q₀ → ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧
  (∀ᶠ q in 𝓝 q₀, q ∈ differential_matrix_data Ω p → valid_params_probabilistic_independence_bounds (p (Ψ q)) q) ∧ ∀ᶠ z in 𝓝 (v, q₀), valid_params_probabilistic_independence_bounds (p z.1) z.2 → Ψ z.2 = z.1
def analytic_fiber_preservation : Prop := ∀ v ∈ Ω, ∀ v' ∈ Ω, valid_params_probabilistic_independence_bounds (p v) (p v') → ∃ g, AnalyticOnNhd ℂ g Ω ∧ g v = v' ∧ ∀ w ∈ Ω, g w ∈ Ω ∧ valid_params_probabilistic_independence_bounds (p w) (p (g w))
def analytic_path_lifting : Prop := ∀ u : ℂ → μ → ℂ, DifferentiableOn ℂ u (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, u t ∈ differential_matrix_data Ω p) → ∀ v ∈ Ω,
  valid_params_probabilistic_independence_bounds (p v) (u 0) → ∃ y : ℂ → Fin N → ℂ, y 0 = v ∧ DifferentiableOn ℂ y (ball 0 1) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ Ω ∧ valid_params_probabilistic_independence_bounds (p (y t)) (u t)
end
def main_conclusion_scheme (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ], (vec_2 D.n ℝ → κ → ℂ) → ℕ → (μ → MvPolynomial κ ℂ) → Prop) : Prop :=
  def_inductive_property_over_bases fun D M κ _ θ => ∀ (μ : Type) [Fintype μ] k (a₀ : μ → MvPolynomial κ ℂ), 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
    structure_involution_properties D.X θ (fun y => cauchy_approximation a₀ (θ y)) → P D M κ μ θ k a₀

def chart_analyticity_property : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ c : group_action_analytic_solution.chart_data_structure D, AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω ∧ local_analytic_section_analytic_homogeneous_polynomial_framework c.Ω (fun v => θ (c.pt v)) ∧
  analytic_fiber_preservation c.Ω fun v => θ (c.pt v)
def homogeneous_map_transfer_property : Prop := ∀ N (κ μ : Type) [Fintype κ] [Fintype μ] (Ω : Set (Fin N → ℂ)) (θ : (Fin N → ℂ) → κ → ℂ) k
  (a₀ : μ → MvPolynomial κ ℂ), IsOpen Ω → AnalyticOnNhd ℂ θ Ω → local_analytic_section_analytic_homogeneous_polynomial_framework Ω θ → 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
  structure_involution_properties Ω θ (fun v => cauchy_approximation a₀ (θ v)) → good_function_structure_probabilistic_independence_bounds (differential_matrix_data Ω θ) (differential_matrix_data Ω fun v => cauchy_approximation a₀ (θ v)) k a₀ ∧
    ∀ a, good_function_structure_probabilistic_independence_bounds (differential_matrix_data Ω θ) (differential_matrix_data Ω fun v => cauchy_approximation a₀ (θ v)) k a → local_analytic_section_analytic_homogeneous_polynomial_framework Ω fun v => cauchy_approximation a (θ v)
def neighborhood_property : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ), IsOpen Ω → local_analytic_section_analytic_homogeneous_polynomial_framework Ω p → analytic_fiber_preservation Ω p → analytic_path_lifting Ω p
def idempotent_existence_proposition : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (f : ℂ × (Fin N → ℂ) → μ → ℂ), IsOpen Ω → Bornology.IsBounded Ω →
  DifferentiableOn ℂ f (ball 0 1 ×ˢ Ω) → analytic_path_lifting Ω (fun v => f (0, v)) →
  (∀ v ∈ Ω, f (0, v) ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, f (t, v) ∈ differential_matrix_data Ω fun v => f (0, v)) →
    ∀ v ∈ Ω, ∃ c : ℂ, deriv (fun t => f (t, v)) 0 = c • f (0, v)
def trace_norm_inequality : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) b (P Q : MvPolynomial σ ℂ), complex_invariance R S → S b →
  (∀ m, IsAlgebraic ℚ (P.coeff m) ∧ IsAlgebraic ℚ (Q.coeff m)) → Transcendental ℚ (eval b P / eval b Q) →
  ∃ c : ℂ → σ → ℂ, c 0 = b ∧ DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def vanishing_on_orbit_implies_zero : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P : MvPolynomial σ ℂ), growth_param_conditions R → Fintype.card σ ≤ R → complex_invariance R S →
  P.totalDegree ≤ R → (∀ x, S x → coordinate_integrality ℂ (A 9 R) x → eval x P = 0) → ∀ x, S x → eval x P = 0
def main_claim_60_from : Prop := main_conclusion_scheme fun D _ κ μ _ _ θ k a₀ => ∀ R, growth_param_conditions R → Fintype.card κ ≤ R → Fintype.card μ ≤ R → k ≤ R →
  complex_invariance R (· ∈ differential_matrix_data D.X θ) → complex_invariance R (· ∈ differential_matrix_data D.X fun y => cauchy_approximation a₀ (θ y)) → ∃ a : μ → MvPolynomial κ ℂ,
    (∀ m, (a m).IsHomogeneous k ∧ analytic_path_structure (A 90 R) (a m)) ∧ ∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (cauchy_approximation a₀ (θ y)) (cauchy_approximation a (θ y))
structure chart_data_structure (D : data_bundle_almost_complex_lattice_automorphic) {κ : Type} {r : ℕ} (θ : vec_2 D.n ℝ → κ → ℂ) (θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (Θ : vec_2 D.n ℝ → Fin r → ℂ) (k l : ℕ)
    (a : Fin r × Fin r → MvPolynomial κ ℂ) : Prop where
  cone : ∀ y ∈ D.X, span_membership_set D.L D.y₀ θ' {y} = differential_matrix_data {y} Θ
  hom : 0 < k ∧ ∀ m, (a m).IsHomogeneous k
  par : ∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (fun m : Fin r × Fin r => Θ y m.1 * Θ y m.2 ^ l) (cauchy_approximation a (θ y))
  inv : structure_involution_properties D.X θ Θ
def product_in_number_field : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M k₀ n (θ : vec_2 D.n ℝ → Fin n → ℂ) r θ' R ζ, 0 < M → 3 ∣ M → galois_descent_framework.cartan_matrix_condition M k₀ θ → growth_param_conditions R → k₀ ≤ R →
  presentation_data_descent_data_frobenius_lifting D.L D.y₀ (r := r) θ' M R ζ → ∃ Θ k a, k ≤ R ∧ chart_data_structure D θ θ' Θ k (k₀ - 1) a ∧ structure_involution_properties D.X θ (fun y => cauchy_approximation a (θ y)) ∧
    complex_invariance (A 9 R) (· ∈ differential_matrix_data D.X fun y => cauchy_approximation a (θ y))
def schmidt_subspace_theorem_analytic_homogeneous_polynomial_framework : Prop := ∀ (B κ ν : Type) [Fintype κ] [Fintype ν] (θ : B → κ → ℂ) (K K' : IntermediateField ℚ ℂ) (w ω k b : ℕ) (W : Set B)
  (g : ν → Fin (w + 2) → MvPolynomial κ ℂ), K ≤ K' → K.relrank K' ≤ b → Fintype.card κ ≤ b → Fintype.card ν ≤ b → w ≤ b → k ≤ b →
  16 ≤ b → depends_on_finitely_many_coords θ K' w ω W → (∀ j i, (g j i).IsHomogeneous k ∧ ∀ m, (g j i).coeff m ∈ K') →
    ∃ P, P ≠ 0 ∧ complex_structure_matrix K (iterated_power_tower_bounded_height_finiteness 2 b * (ω + 1) ^ b) P ∧ ∀ y ∈ W, ∀ j, eval (cauchy_approximation (g j) (θ y)) P = 0
def rank_transfer_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ] r θ θ' Θ k l a, chart_data_structure D (κ := κ) (r := r) θ θ' Θ k l a → ∀ Y w ω,
  matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) Y → depends_on_finitely_many_coords Θ Set.univ w ω Y → ∃ ω', depends_on_finitely_many_coords θ Set.univ w ω' Y
def integer_orthogonal_existence (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ Γ, D.tag_of M ≤ Γ → Γ ≤ D.tag_of 1 → ∀ V, ring_like_structure_on_relation D.L D.y₀ Γ V → (∃ δ, definable_set_via_polynomials D.X θ Set.univ δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → graded_finite_generation d K → ζ ∈ K → definable_set_via_polynomials D.X θ K δ V →
    {W | is_maximal_irreducible_in D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | is_maximal_irreducible_in D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, is_maximal_irreducible_in D.L D.y₀ Γ V W →
        (∃ w ≤ Fintype.card κ, W ⊆ D.X ∧ depends_on_finitely_many_coords θ K w ω W ∧ ∀ Z, W ⊆ Z →
          (∀ Y ⊆ Z, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) Y → ∃ ω', depends_on_finitely_many_coords θ Set.univ w ω' Y) → supported_on_finset D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | schneider_transcendence_height D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ lattice_invariant_set D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def spec_bounded_covering : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → matrix_quadratic_form_bounds.F.Spec D.X θ (F.specific_abbreviation D M) (F.neighborhood_set_def D M) (F.standard_set_property D M) ζ →
  F.quaternion_structure D M θ b C → F.subalgebra_existence_property D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    integer_orthogonal_existence D M θ ζ (fun δ e => (iterated_power_tower_bounded_height_finiteness 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def transfer_bounded_covering : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M (κ : Type) [Fintype κ] r θ θ' Θ k l a (ζ ζ' : ℂ) b C C' infinite_place_coefficient_data, chart_data_structure D (κ := κ) (r := r) θ θ' Θ k l a →
  16 ≤ b → Fintype.card κ ≤ b → r ≤ b → k ≤ b → vanishing_ideal_cone_geometry b ζ → IsAlgebraic ℚ ζ' → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ζ}) →
  integer_orthogonal_existence D M θ ζ C infinite_place_coefficient_data → (∀ δ e, iterated_power_tower_bounded_height_finiteness 3 b * (C (k * δ) (b * e) + C (k * δ) 1 + 1) ^ b ≤ C' δ e) → height_bounded_by D.L D.y₀ θ' M ζ' C' infinite_place_coefficient_data
def restriction_preserves_analytic_homogeneous_polynomial_framework : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ J' ∈ affine_set L J, ∀ M R r (θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ) ζ, presentation_data_descent_data_frobenius_lifting L J θ M R ζ →
  ∃ θ' : Fin r → period_domain_seminorm_axiom_bundle L J' → ℂ, presentation_data_descent_data_frobenius_lifting L J' θ' M R ζ ∧ ∀ c k, height_bounded_by L J' θ' M ζ c k → height_bounded_by L J θ M ζ c k
def goal_g : Prop := F.spec_condition_for_adjoined → K.bounded_set_finiteness → K.bounded_equivalence_instance_one → spec_bounded_covering → restriction_preserves_analytic_homogeneous_polynomial_framework → product_in_number_field → main_claim_60_from → transfer_bounded_covering → ∀ F, sufficient_hypotheses_structure F → field_jacobian_criterion_main

end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework
