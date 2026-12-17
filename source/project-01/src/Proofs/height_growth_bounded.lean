import Proofs.orbit_map_structural_axioms
import Proofs.cayley_transform_lie_algebra
import Proofs.algebraic_group_decomposition
import Proofs.symmetric_matrix_foundation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.height_growth_analytic
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds (sieve_parameter_conditions ex)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_half_plane_abc_analytic_foundation sum_lo_sq_times matrix_analytic_on matrix_fderiv algebraic_dependence_symmetric_matrix_foundation)

section
variable (D : flatness_data)
def integer_matrix_cocycle (γ : gl_int D.n) : sq_matrix D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
def uniformly_expressible_family (g : sq_matrix D.n ℝ) : Prop := N.is_good_transform D g ∧ ∀ y ∈ D.X, g *ᵥ y ∈ D.X
def kronecker_2 (x : vec_2 D.n ℝ) : sq_matrix D.n ℂ := D.e2 (-star (D.co D.y₀ x))
def quadratic_form_entry (y : vec_2 D.n ℝ) : ℝ := ‖D.twisted_determinant (kronecker_2 D y) y‖
def bounded_by_m (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ^ 2 * quadratic_form_entry D y ^ k ≤ C
def fin_prod_equiv_pair (γ : gl_int D.n) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℂ := f (H_det_one γ y) / D.twisted_determinant (integer_matrix_cocycle D γ) y ^ k
def jacobian_rank_deficient (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := ∀ (a : D.cone_data_approximation_admissibility), ∀ x ∈ D.X, ∀ j (y : ℝ → vec_2 D.n ℝ),
  (∀ t : ℝ, 0 ≤ t → D.periodicity_data_structure (a.cone_vector (Pi.single j (I * t))) x (y t)) →
    Tendsto (fun t : ℝ => f (y t) / D.twisted_determinant (D.e2 (a.cone_vector (Pi.single j (I * t)))) x ^ k) atTop (𝓝 0)
variable {D}
def main_arithmetic_geometry_results (a : D.cone_data_approximation_admissibility) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := ∃ ε > 0, ∀ x ∈ a.K, ∀ z y,
  (∀ j, 0 ≤ (z j).im) → D.periodicity_data_structure (a.cone_vector z) x y → ε * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ^ k ≤ ‖f y‖
structure special_direction_structure (a : D.cone_data_approximation_admissibility) (x h : vec_2 D.n ℝ) : Prop where
  mem : x ∈ D.X ∧ h ∈ D.pp x
  triangular_map : ad D.L ℝ h ^ 3 *ᵥ x = ad D.L ℝ h *ᵥ x
  scale_factor : ad D.L ℝ h * (ad D.L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad D.L ℝ h ^ 2 - 1) = 0
  top : ∀ v, ad D.L ℝ h *ᵥ v = v ↔ v ∈ Submodule.span ℝ (Set.range fun j => int_to_rat_coe (mv_poly_zero_coeff (a.N j)))
end

def master_hypothesis : Prop := ∀ D : flatness_data,
  (∀ g, N.is_good_transform D g → ∀ x ∈ D.X, ∀ y, N.is_fixed_point_condition D g x y → D.twisted_determinant g x ≠ 0 ∧ (∀ g', D.twisted_determinant (g' * g) x = D.twisted_determinant g' y * D.twisted_determinant g x) ∧
    quadratic_form_entry D y * ‖D.twisted_determinant g x‖ ^ 2 = ‖D.twisted_determinant (kronecker_2 D x * (g.map star)⁻¹ * g) x‖) ∧
  (∀ g, uniformly_expressible_family D g → uniformly_expressible_family D g⁻¹ ∧ ∀ y ∈ D.X, N.is_fixed_point_condition D (g.map ofReal) y (g *ᵥ y)) ∧
  (∀ γ, preserves_structure D.L D.y₀ γ → uniformly_expressible_family D (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  (∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → quadratic_form_entry D x * quadratic_form_entry D y < ‖D.twisted_determinant (kronecker_2 D x) y‖ ^ 2) ∧
  ∃ (C : ℝ) (c : ℕ), (∀ y ∈ D.X, 0 < quadratic_form_entry D y ∧ quadratic_form_entry D y ≤ 1 ∧ ‖y‖ * quadratic_form_entry D y ≤ C ∧ 1 ≤ C * (1 + ‖y‖) ^ c * quadratic_form_entry D y ∧
    ‖D.co D.y₀ y‖ ≤ C) ∧ ∀ g, uniformly_expressible_family D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖)
def analytic_growth_bound_height_growth_analytic : Prop := ∀ (D : flatness_data) (β : ℂ → vec_2 D.n ℝ), Set.MapsTo β upper_half_plane_abc_analytic_foundation D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) upper_half_plane_abc_analytic_foundation → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ upper_half_plane_abc_analytic_foundation, ‖β u‖ ≤ C * sum_lo_sq_times u ^ c
def ultrafilter_limit_existence : Prop := ∀ (D : flatness_data) P (c : ℝ) U y₁ (𝒰 : Ultrafilter (vec_2 D.n ℝ)), 0 < c → D.compatible_tau_lie U y₁ →
  (∀ᶠ y in (𝒰 : Filter _), y ∈ D.shifted_set U y₁ ∧ D.GoodValuationFamily P c y) → ∃ (a b : D.cone_data_approximation_admissibility) (x₀ h : vec_2 D.n ℝ), special_direction_structure b x₀ h ∧
    (∀ j, mv_poly_zero_coeff (a.N j) ∈ U ∧ ad D.L ℝ h *ᵥ int_to_rat_coe (mv_poly_zero_coeff (a.N j)) = int_to_rat_coe (mv_poly_zero_coeff (a.N j))) ∧ a.K ⊆ D.shifted_set U y₁ ∧ x₀ ∈ a.K ∧
    a.K ∈ 𝓝[D.shifted_set U y₁] x₀ ∧ ∀ (R : ℝ), ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter _),
      ∃ x ∈ O ∩ a.K, ∃ t : Fin a.m → ℝ, (∀ j, R ≤ t j) ∧ D.periodicity_data_structure (a.cone_vector fun j => I * t j) x y
def slice_decomposition_height_growth_analytic : Prop := ∀ (D : flatness_data) (a : D.cone_data_approximation_admissibility) U x₀, D.compatible_tau_lie U x₀ → (∀ j, mv_poly_zero_coeff (a.N j) ∈ U) → ∃ (k : ℕ) (ξ : Fin k → vec_2 D.n ℂ),
  a.m + k = D.ex_mem_degree_sum U x₀ ∧ (∀ i, ξ i ∈ D.slice U x₀) ∧ (∀ z x y, x ∈ D.shifted_set U x₀ → D.periodicity_data_structure (a.cone_vector z) x y → y ∈ D.shifted_set U x₀) ∧
  ∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.shifted_set U x₀] x₀, ∃ p ∈ O,
    N.is_fixed_point_condition D (D.e2 (a.cone_vector p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x
def T_structure : Prop := ∀ (D : flatness_data) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : sq_matrix D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  (∀ y ∈ D.X, D.twisted_determinant g y ≠ 0) ∧ ∀ f ∈ D.tempered_analytic_functions, ∃ E : ℕ → vec_2 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.tangent_space_structure M k (E k) ∧ bounded_by_m D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.tag_of M => f (H_det_one γ.1 y) / D.twisted_determinant (g * integer_matrix_cocycle D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.twisted_determinant g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.tag_of M, H_det_one γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (quadratic_form_entry D y * quadratic_form_entry D y₁) ^ k) atTop (𝓝 0)
def uniform_property_transfer : Prop := ∀ (D : flatness_data) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∀ᶠ k in atTop, ∃ G : vec_2 D.n ℝ → sq_matrix D.n ℂ,
  (∀ i j, (fun y => G y i j) ∈ D.tempered_analytic_functions) ∧ (G y₁).det ≠ 0 ∧ ∀ y ∈ D.X, (1 - D.prime_subgroup y) * G y * D.prime_subgroup D.y₀ = 0 ∧
    ∀ γ ∈ D.tag_of M, G (H_det_one γ y) = D.twisted_determinant (integer_matrix_cocycle D γ) y ^ k • (integer_matrix_cocycle D γ * G y)
def dirichlet_series_approximation_property : Prop := ∀ (D : flatness_data) (ι : Type) (g : ι → sq_matrix D.n ℂ) (f : ι → vec_2 D.n ℝ → ℂ) (C : ℝ) (c : ℕ), (∀ i, D.structure_differentiable_at_zero (f i)) →
  (∀ y ∈ D.X, (∀ i, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.twisted_determinant (g i) y‖ ∧ ‖f i y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖D.twisted_determinant (g i) y‖)) ^ c) ∧
    ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ‖D.twisted_determinant (g i) y‖ ≤ T) → (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c) →
  ∀ k, 2 * c + 2 ≤ k → (fun y => ∑' i, f i y / D.twisted_determinant (g i) y ^ k) ∈ D.tempered_analytic_functions ∧ ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0,
    ∃ s : Finset ι, ∀ y ∈ K, (Summable fun i => ‖f i y / D.twisted_determinant (g i) y ^ k‖) ∧
      ∑' i : {i // i ∉ s}, ‖f i y / D.twisted_determinant (g i) y ^ k‖ ≤ ε
def eigenform_growth_bound_property : Prop := ∀ (D : flatness_data) (b : D.cone_data_approximation_admissibility) x₀ h, special_direction_structure b x₀ h → ∃ (g : sq_matrix D.n ℂ) (C : ℝ) (c : ℕ),
  (∀ z, D.prime_subgroup D.y₀ * g * D.e2 (b.cone_vector z) = D.prime_subgroup D.y₀ * g) ∧ ∀ y ∈ D.X,
    (∀ γ, preserves_structure D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.twisted_determinant (g * integer_matrix_cocycle D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
      (∀ φ ∈ s, ∃ γ, preserves_structure D.L D.y₀ γ ∧ (φ = fun x => D.twisted_determinant (g * integer_matrix_cocycle D γ) x.1) ∧ ‖D.twisted_determinant (g * integer_matrix_cocycle D γ) y‖ ≤ T) →
        (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
def finite_covering_property_height_growth_analytic : Prop := ∀ (D : flatness_data) (M : ℕ) P (c : ℝ) U y₁, 0 < M → 0 < c → D.compatible_tau_lie U y₁ → ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧
  (∀ y ∈ D.shifted_set U y₁, D.GoodValuationFamily P c y → ∃ a ∈ 𝒞, y ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.shifted_set U y₁ ∧ (∀ j, mv_poly_zero_coeff (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.tangent_space_structure M k f ∧ main_arithmetic_geometry_results a k f
def algebra_closure_property : Prop := ∀ D : flatness_data, (∃ 𝓜 : Subalgebra ℂ (vec_2 D.n ℝ → ℂ), ∀ f, f ∈ 𝓜 ↔ f ∈ D.tempered_analytic_functions) ∧ (∀ g, D.twisted_determinant g ∈ D.tempered_analytic_functions) ∧
  ∀ γ k f, preserves_structure D.L D.y₀ γ → (f ∈ D.tempered_analytic_functions → fin_prod_equiv_pair D γ k f ∈ D.tempered_analytic_functions) ∧ (∀ M, D.tangent_space_structure M k f → D.tangent_space_structure M k (fin_prod_equiv_pair D γ k f)) ∧
    (bounded_by_m D k f → bounded_by_m D k (fin_prod_equiv_pair D γ k f))
def assignment_family : Prop := ∀ (D : flatness_data) (M : ℕ) (a : D.cone_data_approximation_admissibility) K, 0 < M → IsCompact K → K ⊆ D.X → ∃ η > 0, ∃ O, IsOpen O ∧
  D.co D.y₀ '' K ⊆ O ∧ (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z, (∀ j, -η < (z j).im) → ∃ y, D.periodicity_data_structure (a.cone_vector z) x y) ∧
  ∀ k f, D.tangent_space_structure M k f → ∃ Θ : (Fin a.m → ℂ) × vec_2 D.n ℂ → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
    (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z y, (∀ j, -η < (z j).im) → D.periodicity_data_structure (a.cone_vector z) x y →
      Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) * D.twisted_determinant (D.e2 (a.cone_vector z)) x ^ k = f y) ∧
    (jacobian_rank_deficient D k f → ∀ p ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0)
def vanishing_implies_zero_property : Prop := ∀ (D : flatness_data) k f, 0 < k → bounded_by_m D k f → jacobian_rank_deficient D k f

end almost_complex_lattice_automorphic.height_growth_analytic
