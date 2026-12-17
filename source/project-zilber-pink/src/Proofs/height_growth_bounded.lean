import Proofs.orbit_map_structural_axioms
import Proofs.cayley_transform_lie_algebra_2
import Proofs.algebraic_group_decomposition
import Proofs.symmetric_matrix_foundation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds ex)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical entropy_bound_function matrix_analytic_on matrix_fderiv algebraic_dependence_symmetric_matrix_foundation)

section
variable (D : data_bundle_almost_complex_lattice_automorphic)
def integer_cast_bound_at_level (γ : gl_int D.n) : sq_matrix D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
def uniformly_expressible_family (g : sq_matrix D.n ℝ) : Prop := N.is_good_transform D g ∧ ∀ y ∈ D.X, g *ᵥ y ∈ D.X
def proj_second_component (x : vec_2 D.n ℝ) : sq_matrix D.n ℂ := D.e2 (-star (D.co D.y₀ x))
def inner_product_of_Z_up (y : vec_2 D.n ℝ) : ℝ := ‖D.twisted_determinant (proj_second_component D y) y‖
def shift_le_out (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ^ 2 * inner_product_of_Z_up D y ^ k ≤ C
def fiber_set_bounded_dependence_structure (γ : gl_int D.n) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℂ := f (multiplicative_action_instance γ y) / D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k
def auxiliary_structure_parametric_polynomial_construction_3 (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := ∀ (a : D.cone_data_approximation_admissibility), ∀ x ∈ D.X, ∀ j (y : ℝ → vec_2 D.n ℝ),
  (∀ t : ℝ, 0 ≤ t → D.structure_morphism_data (a.cone_vector (Pi.single j (I * t))) x (y t)) →
    Tendsto (fun t : ℝ => f (y t) / D.twisted_determinant (D.e2 (a.cone_vector (Pi.single j (I * t)))) x ^ k) atTop (𝓝 0)
variable {D}
def main_arithmetic_geometry_results (a : D.cone_data_approximation_admissibility) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := ∃ ε > 0, ∀ x ∈ a.K, ∀ z y,
  (∀ j, 0 ≤ (z j).im) → D.structure_morphism_data (a.cone_vector z) x y → ε * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ^ k ≤ ‖f y‖
structure special_direction_structure (a : D.cone_data_approximation_admissibility) (x h : vec_2 D.n ℝ) : Prop where
  mem : x ∈ D.X ∧ h ∈ D.pp x
  three_way_shifted_sum : ad D.L ℝ h ^ 3 *ᵥ x = ad D.L ℝ h *ᵥ x
  scale_factor : ad D.L ℝ h * (ad D.L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad D.L ℝ h ^ 2 - 1) = 0
  top : ∀ v, ad D.L ℝ h *ᵥ v = v ↔ v ∈ Submodule.span ℝ (Set.range fun j => int_to_rat_coe (cast_vec_int_to_rat (a.N j)))
end

def image_density_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic,
  (∀ g, N.is_good_transform D g → ∀ x ∈ D.X, ∀ y, N.is_fixed_point_condition D g x y → D.twisted_determinant g x ≠ 0 ∧ (∀ g', D.twisted_determinant (g' * g) x = D.twisted_determinant g' y * D.twisted_determinant g x) ∧
    inner_product_of_Z_up D y * ‖D.twisted_determinant g x‖ ^ 2 = ‖D.twisted_determinant (proj_second_component D x * (g.map star)⁻¹ * g) x‖) ∧
  (∀ g, uniformly_expressible_family D g → uniformly_expressible_family D g⁻¹ ∧ ∀ y ∈ D.X, N.is_fixed_point_condition D (g.map ofReal) y (g *ᵥ y)) ∧
  (∀ γ, preserves_structure D.L D.y₀ γ → uniformly_expressible_family D (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  (∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → inner_product_of_Z_up D x * inner_product_of_Z_up D y < ‖D.twisted_determinant (proj_second_component D x) y‖ ^ 2) ∧
  ∃ (C : ℝ) (c : ℕ), (∀ y ∈ D.X, 0 < inner_product_of_Z_up D y ∧ inner_product_of_Z_up D y ≤ 1 ∧ ‖y‖ * inner_product_of_Z_up D y ≤ C ∧ 1 ≤ C * (1 + ‖y‖) ^ c * inner_product_of_Z_up D y ∧
    ‖D.co D.y₀ y‖ ≤ C) ∧ ∀ g, uniformly_expressible_family D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖)
def analytic_growth_bound_height_growth_analytic : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (β : ℂ → vec_2 D.n ℝ), Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) bounded_coefficient_condition_bounded_growth_radical → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖β u‖ ≤ C * entropy_bound_function u ^ c
def ultrafilter_limit_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) P (c : ℝ) U y₁ (𝒰 : Ultrafilter (vec_2 D.n ℝ)), 0 < c → D.compatible_tau_lie U y₁ →
  (∀ᶠ y in (𝒰 : Filter _), y ∈ D.shifted_set U y₁ ∧ D.approximable_by_witness P c y) → ∃ (a b : D.cone_data_approximation_admissibility) (x₀ h : vec_2 D.n ℝ), special_direction_structure b x₀ h ∧
    (∀ j, cast_vec_int_to_rat (a.N j) ∈ U ∧ ad D.L ℝ h *ᵥ int_to_rat_coe (cast_vec_int_to_rat (a.N j)) = int_to_rat_coe (cast_vec_int_to_rat (a.N j))) ∧ a.K ⊆ D.shifted_set U y₁ ∧ x₀ ∈ a.K ∧
    a.K ∈ 𝓝[D.shifted_set U y₁] x₀ ∧ ∀ (R : ℝ), ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter _),
      ∃ x ∈ O ∩ a.K, ∃ t : Fin a.m → ℝ, (∀ j, R ≤ t j) ∧ D.structure_morphism_data (a.cone_vector fun j => I * t j) x y
def slice_decomposition_height_growth_analytic : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (a : D.cone_data_approximation_admissibility) U x₀, D.compatible_tau_lie U x₀ → (∀ j, cast_vec_int_to_rat (a.N j) ∈ U) → ∃ (k : ℕ) (ξ : Fin k → vec_2 D.n ℂ),
  a.m + k = D.product_height U x₀ ∧ (∀ i, ξ i ∈ D.slice U x₀) ∧ (∀ z x y, x ∈ D.shifted_set U x₀ → D.structure_morphism_data (a.cone_vector z) x y → y ∈ D.shifted_set U x₀) ∧
  ∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.shifted_set U x₀] x₀, ∃ p ∈ O,
    N.is_fixed_point_condition D (D.e2 (a.cone_vector p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x
def integer_matrix_properties : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : sq_matrix D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  (∀ y ∈ D.X, D.twisted_determinant g y ≠ 0) ∧ ∀ f ∈ D.tempered_analytic_functions, ∃ E : ℕ → vec_2 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.symplectic_change_of_basis M k (E k) ∧ shift_le_out D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.tag_of M => f (multiplicative_action_instance γ.1 y) / D.twisted_determinant (g * integer_cast_bound_at_level D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.twisted_determinant g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.tag_of M, multiplicative_action_instance γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (inner_product_of_Z_up D y * inner_product_of_Z_up D y₁) ^ k) atTop (𝓝 0)
def equivariance_of_matrix_family : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∀ᶠ k in atTop, ∃ G : vec_2 D.n ℝ → sq_matrix D.n ℂ,
  (∀ i j, (fun y => G y i j) ∈ D.tempered_analytic_functions) ∧ (G y₁).det ≠ 0 ∧ ∀ y ∈ D.X, (1 - D.filter_add_step y) * G y * D.filter_add_step D.y₀ = 0 ∧
    ∀ γ ∈ D.tag_of M, G (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k • (integer_cast_bound_at_level D γ * G y)
def domain_structural_conditions : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (ι : Type) (g : ι → sq_matrix D.n ℂ) (f : ι → vec_2 D.n ℝ → ℂ) (C : ℝ) (c : ℕ), (∀ i, D.smooth_decay_condition (f i)) →
  (∀ y ∈ D.X, (∀ i, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.twisted_determinant (g i) y‖ ∧ ‖f i y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖D.twisted_determinant (g i) y‖)) ^ c) ∧
    ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ‖D.twisted_determinant (g i) y‖ ≤ T) → (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c) →
  ∀ k, 2 * c + 2 ≤ k → (fun y => ∑' i, f i y / D.twisted_determinant (g i) y ^ k) ∈ D.tempered_analytic_functions ∧ ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0,
    ∃ s : Finset ι, ∀ y ∈ K, (Summable fun i => ‖f i y / D.twisted_determinant (g i) y ^ k‖) ∧
      ∑' i : {i // i ∉ s}, ‖f i y / D.twisted_determinant (g i) y ^ k‖ ≤ ε
def eigenform_growth_bound_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (b : D.cone_data_approximation_admissibility) x₀ h, special_direction_structure b x₀ h → ∃ (g : sq_matrix D.n ℂ) (C : ℝ) (c : ℕ),
  (∀ z, D.filter_add_step D.y₀ * g * D.e2 (b.cone_vector z) = D.filter_add_step D.y₀ * g) ∧ ∀ y ∈ D.X,
    (∀ γ, preserves_structure D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
      (∀ φ ∈ s, ∃ γ, preserves_structure D.L D.y₀ γ ∧ (φ = fun x => D.twisted_determinant (g * integer_cast_bound_at_level D γ) x.1) ∧ ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) y‖ ≤ T) →
        (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
def existence_of_spanning_family_with_growth_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) P (c : ℝ) U y₁, 0 < M → 0 < c → D.compatible_tau_lie U y₁ → ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧
  (∀ y ∈ D.shifted_set U y₁, D.approximable_by_witness P c y → ∃ a ∈ 𝒞, y ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.shifted_set U y₁ ∧ (∀ j, cast_vec_int_to_rat (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.symplectic_change_of_basis M k f ∧ main_arithmetic_geometry_results a k f
def algebra_closure_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∃ 𝓜 : Subalgebra ℂ (vec_2 D.n ℝ → ℂ), ∀ f, f ∈ 𝓜 ↔ f ∈ D.tempered_analytic_functions) ∧ (∀ g, D.twisted_determinant g ∈ D.tempered_analytic_functions) ∧
  ∀ γ k f, preserves_structure D.L D.y₀ γ → (f ∈ D.tempered_analytic_functions → fiber_set_bounded_dependence_structure D γ k f ∈ D.tempered_analytic_functions) ∧ (∀ M, D.symplectic_change_of_basis M k f → D.symplectic_change_of_basis M k (fiber_set_bounded_dependence_structure D γ k f)) ∧
    (shift_le_out D k f → shift_le_out D k (fiber_set_bounded_dependence_structure D γ k f))
def assignment_family : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (a : D.cone_data_approximation_admissibility) K, 0 < M → IsCompact K → K ⊆ D.X → ∃ η > 0, ∃ O, IsOpen O ∧
  D.co D.y₀ '' K ⊆ O ∧ (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z, (∀ j, -η < (z j).im) → ∃ y, D.structure_morphism_data (a.cone_vector z) x y) ∧
  ∀ k f, D.symplectic_change_of_basis M k f → ∃ Θ : (Fin a.m → ℂ) × vec_2 D.n ℂ → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
    (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z y, (∀ j, -η < (z j).im) → D.structure_morphism_data (a.cone_vector z) x y →
      Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) * D.twisted_determinant (D.e2 (a.cone_vector z)) x ^ k = f y) ∧
    (auxiliary_structure_parametric_polynomial_construction_3 D k f → ∀ p ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0)
def vanishing_implies_zero_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) k f, 0 < k → shift_le_out D k f → auxiliary_structure_parametric_polynomial_construction_3 D k f

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices
