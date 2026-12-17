import Proofs.bilinear_form_approximation
import Proofs.matrix_exponential_lift
import Proofs.fast_growing_bounds_algebraic

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.growth_bounds_and_global_properties
open Matrix Complex MeasureTheory Metric almost_complex_lattice_automorphic almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main section_data symplectic_structure height_growth_structure isomorphism_intertwining irreducibility_and_nonzero theta_functoriality root_system_parameters commutant_of_lie_element derivation_as_end)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up)
open descent_approximation_framework (Lift)

def X (k : ℕ) (R : ℝ) : ℝ := Real.exp^[k] R
def structure_admissible_data (c : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < t_pow_r_eq D x y ∧ t_pow_r_eq D x y * (1 + coercion_difference D y x / c) ≤ 1 ∧
  1 ≤ t_pow_r_eq D x y * (1 + coercion_difference D y x) ^ c ∧ (∀ v, evaluation_norm_bound D x v ≤ (1 + √(coercion_difference D y x)) ^ c * evaluation_norm_bound D y v) ∧
  (∀ T : ℝ, (∀ v, evaluation_norm_bound D x v ≤ T * evaluation_norm_bound D y v) → 0 ≤ T → coercion_difference D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.real_quadratic_operator y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (coercion_difference D y x) ∧ evaluation_norm_bound D y y ≤ c ∧
  ∀ v w, evaluation_norm_bound D y (ad D.L ℝ v *ᵥ w) ≤ evaluation_norm_bound D y v * evaluation_norm_bound D y w ∧ (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ w) ^ 2 ≤ evaluation_norm_bound D y v * evaluation_norm_bound D y w
def kernel_zero_submodule (c : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∀ t y, structure_involution_properties D t y → ∃ d ≤ derivation_as_end D, (t = 1 → d = derivation_as_end D) ∧ ∃ β χ, matrix_inverse_data c D t y (d := d) β χ
theorem color_count_decomposition : ackermann_growth_bounds_3 = bounded_existence_for_predicate structure_admissible_data := rfl
theorem chart_existence_equals_uniform_bound_existence : self_referential_bounded_existence_a = bounded_existence_for_predicate kernel_zero_submodule := rfl
def is_constructible_curve (R n : ℕ) : Prop := 8192 ≤ R ∧ n ≤ R ∧ ∃ c ≤ R, ∃ c' ≤ R, 0 < c ∧ ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → structure_admissible_data c D ∧ kernel_zero_submodule c' D
def def_energy_form : Prop := ∀ n R, 8192 * (n + 1) ^ 2 ≤ R → is_constructible_curve R n
def heat_kernel_expansion : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
def growth_bound_structure {n : ℕ} (Q A : sq_matrix n ℝ) (r : ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ r ^ 2 * (v ⬝ᵥ Q *ᵥ v)
def bounded_conjugate_existence : Prop := ∀ n (Q : sq_matrix n ℝ) (K : Set (sq_matrix n ℝ)) (ρ ε : ℝ) (v : sq_matrix n ℝ → ℂ), Q.PosDef → IsPreconnected K → (∀ p ∈ K, growth_bound_structure Q p 1) →
  0 < ρ → ρ ≤ 1 → (∀ p ∈ K, ∀ q ∈ K, growth_bound_structure Q (p - q) ρ → ‖v p - v q‖ ≤ ε) → ∀ p ∈ K, ∀ q ∈ K, ‖v p - v q‖ ≤ (4 * (n + 1) / ρ) ^ (n ^ 2 + 1) * ε
def bounded_kernel_degree_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) ν (R : ℕ), haar_measure_properties D ν → is_constructible_curve R D.n → ∀ k : ℕ, X 2 R ≤ k →
  let w := fun g : bracket_structure D.n => inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ X 2 R * ∫ g, w g ∂ν ∧ ∀ ρ : ℝ, 1 ≤ ρ →
    ∫ g in {g | ρ ≤ k * coercion_difference D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ X 2 R / ρ * ∫ g, w g ∂ν
def matrix_entrywise_analytic_analytic_matrix_implicit_function {n : ℕ} {K : Type} [CommRing K] (R : ℕ) (T : sq_matrix n K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval T P = 0
def additive_combinatorics_sieve : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y (t : Fin 2 → sq_matrix D.n ℝ) (η : ℝ) (R c : ℕ), is_constructible_curve R D.n → (∀ i, structure_involution_properties D (t i) y) →
  (∀ v ∈ D.pp y, (∀ i, t i *ᵥ v = -v) → v = 0) → matrix_entrywise_analytic_analytic_matrix_implicit_function R (1 + t 0 + (1 + t 1)) → 1 ≤ R * η → X 6 R ≤ c → descent_approximation_framework.Std.finset_inr_univ c η D y t
def main_theorem_implication_chain_growth_bounds_and_global_properties : Prop := matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → group_action_analytic_solution.domain_topology_conditions → lie_algebra_padic_definitions → domain_regular_axiom → gl_n_over_l → measure_existence → heat_kernel_expansion → bounded_conjugate_existence → bounded_kernel_degree_bound → additive_combinatorics_sieve
def rational_integral_element_bound : Prop := ∀ n R (T : sq_matrix n ℚ), growth_param_conditions R → n ≤ R → (∀ i j, (T i j).den ≤ R ∧ |(T i j).num| ≤ R) → matrix_entrywise_analytic_analytic_matrix_implicit_function (A 1 R) T
def existence_of_structure_for_D : Prop := ∀ D₀ D ι N Y R (s : sq_matrix _ ℚ) (T : sq_matrix _ ℚ), theta_functoriality D₀ D ι N Y → T * ι = ι * s → (∀ ω ∈ commutant_of_lie_element D, ω * T = T * ω) → matrix_entrywise_analytic_analytic_matrix_implicit_function R s →
  matrix_entrywise_analytic_analytic_matrix_implicit_function R (over_morphism_component_properties T)

section
variable (b : ℝ) (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (t P : sq_matrix D.n ℝ)
def eigenspace_approximation_bound : Prop := ∀ W : Submodule ℝ (vec_2 D.n ℝ), W ≠ ⊥ → (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0) →
  ∃ v ∈ D.pp y, t *ᵥ v = v ∧ evaluation_norm_bound D y v ≤ 1 ∧ ∃ x ∈ W, evaluation_norm_bound D y x ≤ 1 ∧ ∀ z ∈ W, 1 ≤ b * evaluation_norm_bound D y (ad D.L ℝ v *ᵥ x - z)
def structure_idempotent_commutation : Prop := P ≠ 0 ∧ P * P = P ∧ ∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P
end
def bounded_by_s_class (R : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R
def existence_of_approximating_projection (F : ℕ → ℕ) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y t P R, growth_param_conditions R → bounded_by_s_class R D → coordinate_integrality ℝ R y → coordinate_integrality ℝ R t → y ∈ D.X → structure_idempotent_commutation D P →
  (∀ W : Submodule ℝ (vec_2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) →
    W = ⊥) → ∃ P', structure_idempotent_commutation D P' ∧ eigenspace_approximation_bound (F R) D y t P'
def transfer_projection_across_intertwiner : Prop := ∀ D₀ D ι N Y b y (s : sq_matrix _ ℚ) (t : sq_matrix _ ℚ) P, irreducibility_and_nonzero D₀ → irreducibility_and_nonzero D → theta_functoriality D₀ D ι N Y → y ∈ D₀.X → t * ι = ι * s →
  (∀ ω ∈ commutant_of_lie_element D₀, ω * s = s * ω) → (∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω) → structure_idempotent_commutation D₀ P → eigenspace_approximation_bound b D₀ y (over_morphism_component_properties s) P →
    ∃ P', structure_idempotent_commutation D P' ∧ eigenspace_approximation_bound b D (integrality_conditions_main ι y) (over_morphism_component_properties t) P'
def quadratic_form_inequality_growth_bounds_and_global_properties : Prop := ∀ n j (Q S : sq_matrix n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) (T δ : ℝ) (u : vec_2 j ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  0 < T → (T • Q - Q * S).PosSemidef → (B *ᵥ u) ⬝ᵥ Q *ᵥ B *ᵥ u ≤ 1 → 0 ≤ δ →
  (∀ z, T ^ 2 * δ ≤ (S *ᵥ B *ᵥ u - B *ᵥ z) ⬝ᵥ Q *ᵥ (S *ᵥ B *ᵥ u - B *ᵥ z)) → (1 + δ) * h_mu_property Q B ^ 2 ≤ h_mu_property (Q * S) B * h_mu_property (Q * S⁻¹) B
def spectral_gap_inequality : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (t P : sq_matrix D.n ℝ) (R c : ℕ) d β χ, is_constructible_curve R D.n → structure_involution_properties D t D.y₀ → structure_idempotent_commutation D P → eigenspace_approximation_bound R D D.y₀ t P → c ≤ R → d ≤ R →
  matrix_inverse_data c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 1 ≤ X 2 R * s ∧ s ≤ 1 ∧ 1 ≤ X 2 R * η ∧ η ≤ 1 ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * transpose_relation D.L ℝ * B = 0 → (∃ A : sq_matrix j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, h_mu_property (D.real_quadratic_operator (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * h_mu_property (D.real_quadratic_operator D.y₀) B ^ (-s : ℝ)
def main_hypothesis_bundle_growth_bounds_and_global_properties : Prop := analytic_disc_continuation → quadratic_form_inequality_growth_bounds_and_global_properties → spectral_gap_inequality
def has_real_valuation_class (c : ℝ) (n : ℕ) : Prop := 1 ≤ c ∧ ∀ Q : sq_matrix n ℝ, Q.PosDef → ∃ (P : gl_int n) (χ : Fin n → ℝ), Monotone χ ∧
  matrix_quadratic_form_bounds.p_adic_condition c⁻¹ ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * entropy_bound_m Q j ∧
    entropy_bound_m Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : sq_matrix n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → entropy_bound_m Q' j ≤ T ^ j * entropy_bound_m Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        entropy_bound_m Q' j = h_mu_property Q' ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1).submatrix id (Fin.castLE h)))
def main_hypothesis_structure_hypothesis_chains_and_bounded_existence (c : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (Y : ℕ) : Prop := IsField (Algebra.adjoin ℚ (commutant_of_lie_element D)) ∧ ∃ S : Set (sq_matrix D.n ℤ),
  (Submodule.span ℚ (frobenius_lift_framework.map_int_to_rat '' S) : Set (sq_matrix D.n ℚ)) = commutant_of_lie_element D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    evaluation_norm_bound D y (ω.map Int.cast *ᵥ v) ≤ (Y + 2) ^ c * evaluation_norm_bound D y v
theorem chvatal_fair_exists : matrix_structured_properties = ∀ n, ∃ c, has_real_valuation_class c n := rfl
theorem field_bound_equivalence : field_adjoin_span_bound_property = uniform_property_wrapper main_hypothesis_structure_hypothesis_chains_and_bounded_existence := rfl
def number_field_height_bounds_2 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y (l P : sq_matrix D.n ℝ) (R c c' Y Z k : ℕ) (m : ℝ) f, is_constructible_curve R D.n → m ≤ R → has_real_valuation_class m D.n → c' ≤ R → main_hypothesis_structure_hypothesis_chains_and_bounded_existence c' D Y →
  irreducibility_and_nonzero D → |(transpose_relation D.L ℤ).det| ≤ Y → structure_involution_properties D l y → structure_idempotent_commutation D P → eigenspace_approximation_bound R D y l P → X 4 R ≤ c → 0 < k → D.smooth_decay_condition f →
  (∀ x ∈ symplectic_structure D l, p_adic_norm_formula D k f x ≤ 1) → ∀ x ∈ symplectic_structure D l, section_data D Z x →
    ∃ x' ∈ symplectic_structure D l, section_data D ((Y + 2) ^ c) x' ∧ p_adic_norm_formula D k f x ≤ (Y + Z + 2) ^ (c * k) * p_adic_norm_formula D k f x'
def main_theorem_hypotheses_growth_bounds_and_global_properties : Prop := lie_algebra_padic_definitions → domain_regular_axiom → gl_n_over_l → matrix_structured_properties → spectral_gap_inequality → number_field_height_bounds_2
def conjugation_preserves_approximation_growth_bounds_and_global_properties : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) b y t l P α, N.is_good_transform D α → l * α = α * t → structure_idempotent_commutation D P → eigenspace_approximation_bound b D y t P →
  structure_idempotent_commutation D (α * P * α⁻¹) ∧ eigenspace_approximation_bound b D (α *ᵥ y) l (α * P * α⁻¹)
def positive_definite_implies_membership : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y (g g' : sq_matrix D.n ℝ), y ∈ D.X → N.is_good_transform D g → gᵀ * D.real_quadratic_operator y = D.real_quadratic_operator y * g' → g * g' = g' * g →
  (∀ v, v ≠ 0 → 0 < v ⬝ᵥ D.real_quadratic_operator y *ᵥ g *ᵥ v) → g ∈ height_growth_structure D
def rank_bound_property (F : ℕ → ℕ) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) m (ρ : Fin D.n → sq_matrix m ℚ) ψ a y z t e R, growth_param_conditions R → bounded_by_s_class R D → m ≤ R → coordinate_integrality ℝ R y →
  coordinate_integrality ℝ R (fun i => over_morphism_component_properties (ρ i), over_morphism_component_properties ψ, over_morphism_component_properties a, fun i => over_morphism_component_properties (t i), fun i => over_morphism_component_properties (e i)) → quaternion_structure ρ ψ a y z t e →
  ∃ p ∈ Algebra.adjoin ℝ {over_morphism_component_properties a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → _) (A : Fin 2 → sq_matrix m ℝ), (∀ i, g i ∈ height_growth_structure D ∧
    Lift ρ ψ a (g i) (A i) ∧ ∀ u, F R * evaluation_norm_bound D y ((g i * over_morphism_component_properties (t i) * (g i)⁻¹ - over_morphism_component_properties (t i)) *ᵥ u) ≤ evaluation_norm_bound D y u) →
    (A 0 * over_morphism_component_properties (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * over_morphism_component_properties (e 1) * (A 1)⁻¹ * (A 0 * over_morphism_component_properties (e 0) * (A 0)⁻¹ * p)).rank + 2

end fast_growing_bounds_algebraic.growth_bounds_and_global_properties
