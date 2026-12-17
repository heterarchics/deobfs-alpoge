import Proofs.analytic_chart_polynomial_data
import Proofs.local_injective_parametrization
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds ex)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical entropy_bound_function matrix_analytic_on matrix_fderiv algebraic_dependence_symmetric_matrix_foundation)
open MvPolynomial

def injective_fderiv_condition {X κ : Type} [Fintype κ] {N : ℕ} (φ : (Fin N → ℂ) → X) (f : κ → X → ℂ) : Prop :=
  Function.Injective (fderiv ℂ (fun w : Fin (N + 1) → ℂ => fun i => (1 + w 0) * f i (φ (Fin.tail w))) 0)
structure graded_ring_with_local_data (X : Type) (N : ℕ) where
  R : ℕ → Submodule ℂ (X → ℂ)
  J : ℕ → Submodule ℂ (X → ℂ)
  ι : Type
  fin : Finite ι
  K : ι → Set (Fin N → ℂ)
  O : ι → Set (Fin N → ℂ)
  G : ι → Set (Fin N → ℂ)
  π : ι → (Fin N → ℂ) → X
  l : ι → (Fin N → ℂ) → ℂ
  r : ℕ
  t : Fin r → X → ℂ
  one : 1 ∈ R 0 ∧ ∀ i, t i ∈ R 1
  top : ∀ a, IsCompact (K a) ∧ IsOpen (O a) ∧ K a ⊆ O a ∧ O a ⊆ closure (G a) ∧ ∀ p ∈ G a, l a p ≠ 0
  ext : ∀ a j, ∀ f ∈ R j, ∃ F, AnalyticOnNhd ℂ F (O a) ∧ (∀ p ∈ O a ∩ G a, F p = l a p ^ j * f (π a p)) ∧
    (f ∈ J j → ∀ p ∈ O a \ G a, F p = 0)
  block_to_move_alt : ∀ x, ∃ a, ∃ p ∈ K a ∩ G a, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ j, ∀ f ∈ R j, f x = μ ^ j * f (π a p)
  low : ∃ ε > 0, ∀ a, ∀ p ∈ K a ∩ G a, ε ≤ ‖l a p‖ * ‖fun i => t i (π a p)‖
structure good_data_structure_padic_valuation_ring (X : Type) (N : ℕ) extends graded_ring_with_local_data X N where
  φ : X → (Fin N → ℂ) → X
  ne : Nonempty X
  mul : ∀ i j, J j ≤ R j ∧ ∀ f ∈ R i, (∀ g ∈ R j, f * g ∈ R (i + j) ∧ (f * g = 0 → f = 0 ∨ g = 0)) ∧ ∀ g ∈ J j, f * g ∈ J (i + j)
  loc : ∀ x, φ x 0 = x ∧ ∀ j, ∀ f ∈ R j, AnalyticAt ℂ (fun v => f (φ x v)) 0
  pt : ∀ x, (∃ j, ∃ χ ∈ J j, χ x ≠ 0) ∧ ∃ j, ∃ f : Fin (N + 1) → X → ℂ, 0 < j ∧ (∀ i, f i ∈ R j) ∧ injective_fderiv_condition (φ x) f
  wr : ∀ j (f : Fin (N + 1) → X → ℂ), (∀ i, f i ∈ R j) → ∃ e, ∃ w ∈ R e, ∀ x, w x ≠ 0 ↔ injective_fderiv_condition (φ x) f

def polynomial_growth_bound_height_growth_analytic : Prop := ∀ X N (A : graded_ring_with_local_data X N), ∃ C : ℕ, ∀ j, Module.Finite ℂ (A.R j) ∧ Module.finrank ℂ (A.R j) ≤ C * (j + 1) ^ N ∧
  ∀ f ∈ A.R j, ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B * ‖fun i => A.t i x‖ ^ j
def separating_function_system : Prop := ∀ (X : Type) (r : ℕ) (t : Fin r → X → ℂ), ∃ (m : ℕ) (η : Fin m → X → ℂ) (C : ℝ),
  (∀ i, η i ∈ Submodule.span ℂ (Set.range t)) ∧ (∀ x, ‖fun i => t i x‖ ≤ C * ‖fun i => η i x‖) ∧
    ∀ k (P : MvPolynomial (Fin m) ℂ), P.IsHomogeneous k → (∀ x, eval (fun i => η i x) P = 0) → P = 0
def coordinate_bound_implies_monic_polynomial : Prop := ∀ (κ : Type) [Fintype κ] (m : ℕ) (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ) (i : Fin m → κ) (j : κ)
  (C : ℝ) (e : ℕ), P.IsPrime → h ∉ P → (∀ Q, rename i Q ∈ P → Q = 0) →
    (∀ z ∈ zeroLocus ℂ P, eval z h ≠ 0 → ‖z j‖ ≤ C * ‖z ∘ i‖ ^ e) →
    ∃ Q : Polynomial (MvPolynomial (Fin m) ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P
def f_implies_coordinate_bound : Prop := matrix_quadratic_form_bounds.F.sl2_decomposition_existence → coordinate_bound_implies_monic_polynomial
def prime_vanishing_ideal_characterization : Prop := ∀ X N (A : good_data_structure_padic_valuation_ring X N) (κ : Type) [Fintype κ] (b : κ → ℕ) (u : κ → X → ℂ) (c : κ) (j : ℕ) (κ' : Type) [Fintype κ']
  (i : κ' → κ), (∀ k, u k ∈ A.R (b k)) → u c ∈ A.J (b c) → 0 < j → (∀ k, b (i k) = j) →
    (∃ C : ℝ, ∀ x, ‖fun k => A.t k x‖ ^ j ≤ C * ‖fun k => u (i k) x‖) → (∀ x, u c x ≠ 0 → injective_fderiv_condition (A.φ x) (u ∘ i)) →
    let S := {z : κ → ℂ | ∃ (s : ℂ) (x : X), z = fun k => s ^ b k * u k x}
    (vanishingIdeal ℂ S).IsPrime ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ S), z c ≠ 0 → z ∈ S
def implies_growth_and_prime_ideal : Prop := matrix_quadratic_form_bounds.analytic_zariski_dense_extension → polynomial_growth_bound_height_growth_analytic → prime_vanishing_ideal_characterization
def eventual_multiplication_by_coordinates : Prop := ∀ X N (A : good_data_structure_padic_valuation_ring X N), ∃ e, ∀ j, e ≤ j →
  A.R (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.R j ∧ A.J (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.J j
def all_hypotheses_imply_coordinate_generation : Prop := polynomial_growth_bound_height_growth_analytic → separating_function_system → coordinate_bound_implies_monic_polynomial → prime_vanishing_ideal_characterization → eventual_multiplication_by_coordinates
def polynomial_representation_of_graded_ring : Prop := ∀ X N (A : good_data_structure_padic_valuation_ring X N), ∃ (e r : ℕ) (θ : X → Fin r → ℂ) (𝒯 : Finset (Finset (Fin r))), 0 < e ∧
  (∀ j f, f ∈ A.R (e * j) ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ x, f x = eval (θ x) P) ∧
  matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting Set.univ θ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ i, T = {i} ∧ (fun x => θ x i) ∈ A.J e) ∧ ∀ x, injective_fderiv_condition (A.φ x) fun i y => θ y i
def hypotheses_imply_polynomial_representation : Prop := polynomial_growth_bound_height_growth_analytic → prime_vanishing_ideal_characterization → eventual_multiplication_by_coordinates → polynomial_representation_of_graded_ring
def eventually_section_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) U y, 0 < M → 3 ∣ M → D.compatible_tau_lie U y → ∃ (k : ℕ) (A : graded_ring_with_local_data (D.shifted_set U y) (D.product_height U y)), 0 < k ∧
  ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.symplectic_change_of_basis M (k * j) f ∧ φ = fun x => f x.1) ∧
    (φ ∈ A.J j ↔ ∃ f, D.symplectic_change_of_basis M (k * j) f ∧ (∀ γ, preserves_structure D.L D.y₀ γ → auxiliary_structure_parametric_polynomial_construction_3 D (k * j) (fiber_set_bounded_dependence_structure D γ (k * j) f)) ∧ φ = fun x => f x.1)
def main_implication_chain_height_growth_analytic : Prop := self_referential_property → N.arc_relation_property → N.structural_axioms → N.spectral_data_statement → slice_decomposition_height_growth_analytic → F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.galois_gl_finite_fiber → F.axiom_equivariance → F.axiom_finite_level_set → image_density_property → algebra_closure_property → existence_of_spanning_family_with_growth_bound → assignment_family → eventually_section_approximation
def secondary_implication_height_growth_analytic : Prop := F.gram_matrix_determinant → algebra_closure_property → integer_matrix_properties → eventually_section_approximation → polynomial_growth_bound_height_growth_analytic → F.bounded_linear_independence_cardinality_center_axioms_and_special_points
def extended_implication_chain_height_growth_analytic : Prop := self_referential_property → N.arc_relation_property → N.structural_axioms → F.theta_abelian_variety_heights → F.gram_matrix_determinant → group_action_analytic_solution.domain_topology_conditions → group_action_analytic_solution.m_property → group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution → image_density_property → algebra_closure_property → integer_matrix_properties → existence_of_spanning_family_with_growth_bound → assignment_family → vanishing_implies_zero_property → eventually_section_approximation →
  polynomial_representation_of_graded_ring → divisibility_base_property

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices
