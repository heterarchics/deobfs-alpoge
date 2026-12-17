import Proofs.unitary_rep_lcssa_transfer
import Proofs.automorphic_forms_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open Metric Filter Topology

def int_to_real_matrix_map {n : ℕ} (v : vec_2 n ℤ) : vec_2 n ℝ := int_to_rat_coe (cast_vec_int_to_rat v)
def bounded_rational_solution_existence_bounded_complex_field_properties : Prop := ∀ n, ∃ c : ℕ, ∀ (B : ℕ) (R : Set (vec_2 n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → vec_2 n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : vec_2 n ℝ, (∀ r ∈ R, int_to_real_matrix_map r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => int_to_real_matrix_map (v j))) ∧ ∀ K : sq_matrix n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : vec_2 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
def approximate_eigenvector_condition : Prop := bounded_existence_for_predicate fun c D => ∀ x ∈ D.X, ∀ v, c * coercion_difference D x v ≤ 1 → ∃ x' ∈ D.X, coercion_difference D x x' ≤ c * coercion_difference D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
def main_implication_chain_matrix_determinant_diophantine_approximation_2 : Prop := ackermann_growth_bounds_3 → spectral_and_orbit_bound → bounded_rational_solution_existence_bounded_complex_field_properties → approximate_eigenvector_condition → fixed_point_approximation_matrix_determinant_diophantine_approximation
def central_finiteness_implies_main : Prop := ackermann_growth_bounds_3 → spectral_and_orbit_bound → property_with_bound

def diophantine_approximation_property_matrix_determinant_diophantine_approximation_2 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c₀ : ℕ, ∀ C : ℕ, ∃ e : Fin c₀ → ℕ, ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
def unit_congruence_pair {n : ℕ} (P : gl_int n) (a : Fin n → ℤ) (b : ℤ) : nat_le_mul_class n := Submodule.span ℚ ((fun i => cast_vec_int_to_rat (P.1ᵀ i)) '' {i | b ≤ a i})
structure pure_shimura_bounds_composite_structure (D : data_bundle_almost_complex_lattice_automorphic) (T C : ℕ) (y y₁ h : vec_2 D.n ℝ) : Prop where
  pt : 2 ≤ T ∧ section_data D T y₁ ∧ h ∈ D.pp y₁ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁
  to_module_map : ∃ (P : gl_int D.n) (a : Fin D.n → ℤ) (ψ : ℤ → ℝ), N.step_function_structure_entropy_decomposition_determinant D (unit_congruence_pair P a) ∧ (∀ i, evaluation_norm_bound D y₁ (int_to_real_matrix_map (P.1ᵀ i)) ≤ T ∧
    ad D.L ℝ h *ᵥ int_to_real_matrix_map (P.1ᵀ i) - ψ (a i) • int_to_real_matrix_map (P.1ᵀ i) ∈ real_span_lie (unit_congruence_pair P a (a i + 1))) ∧ ψ 0 = 0 ∧
    ∀ b ∈ insert 0 (Set.range a), ∀ c ∈ insert 0 (Set.range a), c < b → C * Real.log T ≤ ψ b - ψ c
def decomposition_existence_matrix_determinant_diophantine_approximation : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, uniform_property_wrapper fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, pure_shimura_bounds_composite_structure D T C y y₁ h
def main_implication_decomposition : Prop := ackermann_growth_bounds_3 → diophantine_approximation_property_matrix_determinant_diophantine_approximation_2 → decomposition_existence_matrix_determinant_diophantine_approximation
def invariance_under_involution : Prop := bounded_existence_for_predicate fun c D => ∀ T C y y₁ h t, c ≤ C → pure_shimura_bounds_composite_structure D T C y y₁ h → uniformly_expressible_family D (over_morphism_component_properties t) → denominators_bounded_by T t → integrality_conditions_main t y = y → integrality_conditions_main t h = h
def spectral_decomposition_property_matrix_determinant_diophantine_approximation : Prop := bounded_existence_for_predicate fun c D => ∀ T C y y₁ h s τ κ, 0 < C → pure_shimura_bounds_composite_structure D T C y y₁ h → Lie.symplectic_change_of_basis D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (vec_2 D.n ℤ), (∀ v ∈ S, evaluation_norm_bound D y₁ (int_to_real_matrix_map v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (int_to_real_matrix_map '' S)) ∧
  (∃ b : D.cone_data_approximation_admissibility, matrix_entrywise_analytic_complex_structure_analytic_matrices.special_direction_structure b y₁ (∑ j, κ j) ∧ ∀ j, evaluation_norm_bound D y₁ (int_to_real_matrix_map (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → uniformly_expressible_family D (over_morphism_component_properties t) → t * t = 1 → denominators_bounded_by T t →
    integrality_conditions_main t y₁ = y₁ → integrality_conditions_main t h = h → ∃ (a : D.cone_data_approximation_admissibility) (j : Fin a.m), integrality_conditions_main t (int_to_real_matrix_map (a.N j)) = int_to_real_matrix_map (a.N j) ∧ T ^ C * evaluation_norm_bound D y (int_to_real_matrix_map (a.N j)) ≤ T ^ c
def main_implication_spectral : Prop := ackermann_growth_bounds_3 → bounded_rational_solution_existence_bounded_complex_field_properties → spectral_decomposition_property_matrix_determinant_diophantine_approximation
def main_implication_chain_1_matrix_determinant_diophantine_approximation_2 : Prop := decomposition_existence_matrix_determinant_diophantine_approximation → invariance_under_involution → spectral_decomposition_property_matrix_determinant_diophantine_approximation → weighted_l1_ball
def main_implication_chain_2_matrix_determinant_diophantine_approximation_2 : Prop := ackermann_growth_bounds_3 → packing_bound → decomposition_existence_matrix_determinant_diophantine_approximation → covering_bound_for_group_action
def h_evaluation_property : Prop := uniform_property_wrapper fun c D X => ∀ B l y, D.matroid_isomorphism D l → denominators_bounded_by B l → y ∈ symplectic_structure D (over_morphism_component_properties l) → ∃ y₁ ∈ symplectic_structure D (over_morphism_component_properties l),
  section_data D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, section_data D Z y → coercion_difference D y₁ y ≤ (X + B + Z + 2) ^ c
def h_main_hypothesis_b : Prop := ackermann_growth_bounds_3 → decomposition_existence_matrix_determinant_diophantine_approximation → invariance_under_involution → h_evaluation_property

def phragmen_lindelof_bound_matrix_determinant_diophantine_approximation : Prop := ∀ (F : ℂ → ℂ) (s p M : ℝ), 0 < s → 0 < p → DifferentiableOn ℂ F {z | -2 * s < z.im} →
  (∀ z, -2 * s < z.im → F (z + p) = F z) → (∀ z : ℂ, z.im = -s → ‖F z‖ ≤ M) → Tendsto F (comap im atTop) (𝓝 0) →
    ‖F 0‖ ≤ M * Real.exp (-(2 * Real.pi * s / p))
def real_ranking_asymptotic : Prop := bounded_existence_for_predicate fun c D => ∀ (a : D.cone_data_approximation_admissibility) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * evaluation_norm_bound D y (int_to_real_matrix_map (a.N j)) ≤ 1 →
  ∃ (β : ℂ → vec_2 D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.smooth_decay_condition f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.structure_morphism_data (a.cone_vector (Pi.single j z)) y (β z) ∧ inner_product_of_Z_up D (β z) * ‖D.twisted_determinant (D.e2 (a.cone_vector (Pi.single j z))) y‖ ^ 2 = p z.im * inner_product_of_Z_up D y
def main_implication_analytic : Prop := domain_regular_axiom → ackermann_growth_bounds_3 → self_referential_bounded_existence_a → real_ranking_asymptotic
def main_theorem_final_matrix_determinant_diophantine_approximation : Prop := lie_algebra_padic_definitions → decomposition_existence_matrix_determinant_diophantine_approximation → invariance_under_involution → spectral_decomposition_property_matrix_determinant_diophantine_approximation → phragmen_lindelof_bound_matrix_determinant_diophantine_approximation → real_ranking_asymptotic → step_5_property

def coefficient_integrality_bound : Prop := bounded_existence_for_predicate fun c D => ∀ T y y₁ h M, pure_shimura_bounds_composite_structure D T c y y₁ h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.symplectic_change_of_basis M c E ∧
  1 ≤ p_adic_norm_formula D c E y * √(t_pow_r_eq D y y₁ ^ c) ∧ ∀ Z x, section_data D Z x → p_adic_norm_formula D c E x ≤ (T + Z) ^ c ^ 2
def lie_module_invariant_subspace_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y h s τ κ (m : ℕ) (W : Submodule ℝ ((Fin m → Fin D.n) → ℝ)) (χ : ℝ), y ∈ D.X →
  Lie.symplectic_change_of_basis D.L y h (s := s) τ κ → (∀ w ∈ W, matrix_entrywise_analytic_complex_structure_analytic_matrices.G.kronecker_derivative_map (Fin m) (ad D.L ℝ h) *ᵥ w = χ • w ∧ ∀ (ν : ℝ) x, 0 ≤ ν →
    ad D.L ℝ (∑ j, κ j) *ᵥ x = ν • x → matrix_entrywise_analytic_complex_structure_analytic_matrices.G.kronecker_derivative_map (Fin m) (ad D.L ℝ x) *ᵥ w ∈ W) → ∃ V ≥ W,
    (∀ γ ∈ D.tag_of 3, ∀ v ∈ V, matrix_entrywise_analytic_complex_structure_analytic_matrices.G.t_pow_r_eq (Fin m) (over_morphism_component_properties (map_int_to_rat γ)) *ᵥ v ∈ V) ∧ ∀ v ∈ V, v ⬝ᵥ matrix_entrywise_analytic_complex_structure_analytic_matrices.G.t_pow_r_eq (Fin m) (D.real_quadratic_operator y) *ᵥ v ≤
      Real.exp (2 * χ) * (v ⬝ᵥ matrix_entrywise_analytic_complex_structure_analytic_matrices.G.t_pow_r_eq (Fin m) (D.real_quadratic_operator (NormedSpace.exp (ad D.L ℝ h) *ᵥ y)) *ᵥ v)
def main_implies_lie_bound : Prop := gl_n_over_l → stability_from_coprime_condition → lie_module_invariant_subspace_bound
def main_implies_approximation : Prop := domain_regular_axiom → ackermann_growth_bounds_3 → packing_bound → bounded_rational_solution_existence_bounded_complex_field_properties → spectral_decomposition_property_matrix_determinant_diophantine_approximation → lie_module_invariant_subspace_bound → coefficient_integrality_bound
def level_raising_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T M k : ℕ) f, 0 < M → D.symplectic_change_of_basis M k f → ∃ C : ℝ, ∀ y y₁ h, pure_shimura_bounds_composite_structure D T 1 y y₁ h →
  p_adic_norm_formula D k f y * √(t_pow_r_eq D y y₁ ^ k) ≤ C
def spanning_set_property : Prop := ∀ (r : ℕ) (G : Type) [Fintype G] (A : G → sq_matrix r ℂ), (∀ g, (A g).det ≠ 0) → ∃ (s : Finset (vec_2 r ℂ)) (C : ℝ),
  ∀ x : vec_2 r ℂ, ‖x‖ ^ Fintype.card G ≤ C * ∑ b ∈ s, ‖∏ g, b ⬝ᵥ A g *ᵥ x‖
def main_implies_final : Prop := ackermann_growth_bounds_3 → decomposition_existence_matrix_determinant_diophantine_approximation → coefficient_integrality_bound → level_raising_bound → spanning_set_property → existence_of_spanning_family_with_growth_bound

def fast_growing_structure {e : ℕ} (Ω : Set (Fin e → ℂ)) (a : ℕ) (f : (Fin e → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ * infDist z Ωᶜ ^ a ≤ C
def holomorphic_linear_decomposition_matrix_determinant_diophantine_approximation_2 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a f, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → 0 ∈ Ω → 0 < a → fast_growing_structure Ω a f →
  ∃ g : Fin e → _, (∀ j, fast_growing_structure Ω a (g j)) ∧ ∀ z ∈ Ω, f z = f 0 + ∑ j, z j * g j z
def holomorphic_ideal_membership : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a m μ (l : Fin m → (Fin e → ℂ) → ℂ), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
  0 ∈ Ω → 0 < a → (∀ i, fast_growing_structure Ω a (l i)) → (∀ j, ∃ b : Fin m → (Fin e → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
    ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z) → ∃ G, fast_growing_structure Ω (m * a) G ∧ G 0 ≠ 0 ∧ ∀ z ∈ Ω, z ≠ 0 → (∀ i, l i z = 0) → G z = 0
def decomposition_implies_ideal_membership_matrix_determinant_diophantine_approximation : Prop := holomorphic_linear_decomposition_matrix_determinant_diophantine_approximation_2 → holomorphic_ideal_membership
def step_two_norm_bound : Prop := bounded_existence_for_predicate fun c D => (∀ M k f, 0 < M → D.symplectic_change_of_basis M k f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (c * k)) ∧
  ∀ β, cartan_matrix_condition D β → ∃ C : ℝ, ∀ y ∈ D.X, ∀ z : Fin (derivation_as_end D) → ℂ, D.co D.y₀ y = ∑ i, z i • β i → 0 < derivation_as_end D →
    let d := infDist z {w | ∑ i, w i • β i ∉ D.co D.y₀ '' D.X}
    (1 + ‖y‖) * d ≤ C ∧ 1 ≤ C * (1 + ‖y‖) * d
def series_convergence_and_approximation : Prop := bounded_existence_for_predicate fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.smooth_decay_condition h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.symplectic_change_of_basis M k (good_tuple_structure_polynomial_representation_and_determinant_solvers.final_property D (D.tag_of M) k h) ∧ shift_le_out D k (good_tuple_structure_polynomial_representation_and_determinant_solvers.final_property D (D.tag_of M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.tag_of M => prime_span_is_prime D v (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ.1 k h) y) (prime_span_is_prime D v (good_tuple_structure_polynomial_representation_and_determinant_solvers.final_property D (D.tag_of M) k h) y)
def prior_props_implies_series_convergence : Prop := domain_regular_axiom → ackermann_growth_bounds_3 → sum_decay_bound → series_convergence_and_approximation
def final_reduction_chain_matrix_determinant_diophantine_approximation : Prop := divisibility_base_property → holomorphic_ideal_membership → step_two_norm_bound → series_convergence_and_approximation → frame_orthogonality_property

def rational_functional_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (a : D.cone_data_approximation_admissibility) (j : Fin a.m), irreducibility_and_nonzero D → growth_param_conditions D → ∀ φ : sq_matrix D.n ℚ →ₗ[ℚ] ℚ, φ 1 < 0 → ∀ m : ℚ,
  ∃ γ ∈ D.tag_of 3, ∃ ε ∈ commutant_of_lie_element D, φ ε < m ∧ ∀ ω ∈ commutant_of_lie_element D, map_int_to_rat γ *ᵥ ω *ᵥ cast_vec_int_to_rat (a.N j) = (ε * ω) *ᵥ cast_vec_int_to_rat (a.N j)
def main_implication_a_matrix_determinant_diophantine_approximation_2 : Prop := algebraic_group_decomposition.is_bounded_matrix → field_adjoin_span_bound_property → rational_functional_approximation
def vanishing_coefficient_propagation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (a : D.cone_data_approximation_admissibility) (j : Fin a.m) k φ (m : ℕ), irreducibility_and_nonzero D → growth_param_conditions D → D.smooth_decay_condition φ → good_tuple_structure_polynomial_representation_and_determinant_solvers.hensel_structure D (D.tag_of 3) k φ →
  let c := fun (r : ℤ) x => ∫ t in (0 : ℝ)..1, matrix_quadratic_form_bounds.ex (-(r * t)) * φ (NormedSpace.exp (ad D.L ℝ ((6 * t) • int_to_real_matrix_map (a.N j))) *ᵥ x) /
    real_part_of_2i_mu D (NormedSpace.exp (ad D.L ℝ ((6 * t) • int_to_real_matrix_map (a.N j)))) x ^ k
  (∀ r < -(m : ℤ), ∀ x ∈ D.X, c r x = 0) → ∀ r < 0, ∀ x ∈ D.X, c r x = 0
def main_implication_b_matrix_determinant_diophantine_approximation_2 : Prop := lie_algebra_padic_definitions → field_adjoin_span_bound_property → rational_functional_approximation → vanishing_coefficient_propagation
def main_implication_c_matrix_determinant_diophantine_approximation : Prop := vanishing_coefficient_propagation → divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation
def isomorphism_existence : Prop := ∀ D₀ D ι D' ι' N X N' X', irreducibility_and_nonzero D₀ → irreducibility_and_nonzero D → irreducibility_and_nonzero D' → theta_functoriality D₀ D ι N X → theta_functoriality D₀ D' ι' N' X' → D.n = D'.n →
  ∃ g, isomorphism_intertwining D D' g ∧ g * map_to_real_x ι = map_to_real_x ι' ∧ ∀ ω ∈ commutant_of_lie_element D, ∃ ω' ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D'), g * over_morphism_component_properties ω = ω' * g
def dimension_bound_matrix_determinant_diophantine_approximation : Prop := ∀ D₀, irreducibility_and_nonzero D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X k j (f : Fin j → vec_2 D.n ℝ → ℂ), irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X →
  (∀ i, D.symplectic_change_of_basis 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * derivation_as_end D + 1)
def main_implication_d_matrix_determinant_diophantine_approximation : Prop := lie_algebra_padic_definitions → domain_regular_axiom → gl_n_over_l → ackermann_growth_bounds_3 → self_referential_bounded_existence_a → isomorphism_existence → h_evaluation_property → step_5_property → number_field_height_bounds_2 → good_data → property_with_bound → dimension_bound_matrix_determinant_diophantine_approximation
def dense_matrix_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w r (z : vec_2 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.symplectic_change_of_basis M w (z · i)) →
  (∀ k f, D.symplectic_change_of_basis M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → Dense {A : Matrix (Fin (derivation_as_end D + 1)) (Fin r) ℂ |
    is_good_basis D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, filtration_pair D Γ Y → poly_degree_bound_structure D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x}
def main_implication_e_chain : Prop := divisibility_base_property → existence_of_spanning_family_with_growth_bound → dense_matrix_existence → frame_orthogonality_property → dimension_bound_matrix_determinant_diophantine_approximation → E.quotient_ker_one_minus_sigma_mod_range → rank_transfer_property
def compact_escape_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w r (z : vec_2 D.n ℝ → Fin r → ℂ) β J, 0 < M → 3 ∣ M → (∀ i, D.symplectic_change_of_basis M w (z · i)) → cartan_matrix_condition D β →
  D.symplectic_change_of_basis M (w * (derivation_as_end D + 1) + 1) (taylor_determinant D β fun x => z x ∘ J) ∧ shift_le_out D (w * (derivation_as_end D + 1) + 1) (taylor_determinant D β fun x => z x ∘ J) ∧
    ∀ C : ℝ, 0 < w → (∀ k f, D.symplectic_change_of_basis M (w * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k) → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ jet_universe_contains_special_set (D.tag_of M) K, C ≤ ‖z y‖ * √(inner_product_of_Z_up D y ^ w)
def main_implication_f_chain : Prop := existence_of_spanning_family_with_growth_bound → dense_matrix_existence → frame_orthogonality_property → divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation → rank_transfer_property → compact_escape_bound → extension_rank_statement

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
