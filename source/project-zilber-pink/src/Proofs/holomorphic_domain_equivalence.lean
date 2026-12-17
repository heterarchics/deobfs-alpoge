import Proofs.matrix_determinant_diophantine

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open MeasureTheory Metric

section
variable (D : data_bundle_almost_complex_lattice_automorphic)
def coercion_difference (y x : vec_2 D.n ℝ) : ℝ := evaluation_norm_bound D y (x - y)
def t_pow_r_eq (x y : vec_2 D.n ℝ) : ℝ := inner_product_of_Z_up D x * inner_product_of_Z_up D y / ‖D.twisted_determinant (proj_second_component D y) x‖ ^ 2
def matrix_map_subtype (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (y x : vec_2 D.n ℝ) : ℂ := f x * D.twisted_determinant (proj_second_component D y) x ^ k / √(inner_product_of_Z_up D y ^ k)
def real_part_of_2i_mu (g : sq_matrix D.n ℝ) (x : vec_2 D.n ℝ) : ℂ := D.twisted_determinant (g.map ofReal) x
def structure_involution_properties (t : sq_matrix D.n ℝ) (y : vec_2 D.n ℝ) : Prop := uniformly_expressible_family D t ∧ t * t = 1 ∧ t *ᵥ y = y ∧ y ∈ D.X
def holomorphic_extension (y : vec_2 D.n ℝ) (A : Set (vec_2 D.n ℝ)) (f : vec_2 D.n ℝ → ℂ) : Prop :=
  ∃ φ, DifferentiableOn ℂ φ (D.co y '' A) ∧ ∀ x ∈ A, f x = φ (D.co y x)
end
def bounded_existence_for_predicate (P : ℕ → data_bundle_almost_complex_lattice_automorphic → Prop) : Prop := ∀ n, ∃ c : ℕ, 0 < c ∧ ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → P c D

def lie_algebra_padic_definitions : Prop := ∀ (D₁ D : data_bundle_almost_complex_lattice_automorphic) g, isomorphism_intertwining D₁ D g → Set.BijOn (g *ᵥ ·) D₁.X D.X ∧ (∀ y v, evaluation_norm_bound D (g *ᵥ y) (g *ᵥ v) = evaluation_norm_bound D₁ y v) ∧
  (∀ y x, D.co (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ D₁.co y x) ∧ (∀ f, D.smooth_decay_condition f ↔ D₁.smooth_decay_condition fun x => f (g *ᵥ x)) ∧
  ∃ j ∈ D₁.tempered_analytic_functions, (fun x => (j x)⁻¹) ∈ D₁.tempered_analytic_functions ∧ (∀ x ∈ D₁.X, ‖j x‖ ^ 2 * inner_product_of_Z_up D (g *ᵥ x) = inner_product_of_Z_up D₁ x ∧ ∀ y ∈ D₁.X,
    D.twisted_determinant (proj_second_component D (g *ᵥ y)) (g *ᵥ x) * j x * star (j y) = D₁.twisted_determinant (proj_second_component D₁ y) x) ∧ ∀ h₁ h, h * g = g * h₁ → (uniformly_expressible_family D h ↔ uniformly_expressible_family D₁ h₁) ∧
      (h ∈ height_growth_structure D ↔ h₁ ∈ height_growth_structure D₁) ∧ (uniformly_expressible_family D h → ∀ x ∈ D₁.X, real_part_of_2i_mu D h (g *ᵥ x) * j x = j (h₁ *ᵥ x) * real_part_of_2i_mu D₁ h₁ x)
def domain_regular_axiom : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, (∀ f, D.smooth_decay_condition f ↔ holomorphic_extension D y D.X f) ∧ D.twisted_determinant (proj_second_component D y) y = inner_product_of_Z_up D y ∧ (∀ x ∈ D.X,
  D.twisted_determinant (proj_second_component D y) x = star (D.twisted_determinant (proj_second_component D x) y) ∧ D.twisted_determinant (proj_second_component D y) x ≠ 0 ∧ coercion_difference D y x = coercion_difference D x y ∧ ∀ g, uniformly_expressible_family D g →
    D.twisted_determinant (proj_second_component D (g *ᵥ y)) (g *ᵥ x) * real_part_of_2i_mu D g x * star (real_part_of_2i_mu D g y) = D.twisted_determinant (proj_second_component D y) x) ∧ ∀ θ : ℝ, ∀ x ∈ D.X,
      D.co y (NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ x) = exp (-(θ * I)) • D.co y x
def gl_n_over_l : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, IsClosed (height_growth_structure D) ∧ (∀ x, NormedSpace.exp (ad D.L ℝ x) ∈ height_growth_structure D) ∧
  (∀ g ∈ height_growth_structure D, uniformly_expressible_family D g ∧ g⁻¹ ∈ height_growth_structure D ∧ ∀ h ∈ height_growth_structure D, g * h ∈ height_growth_structure D) ∧
  (∀ O ∈ nhds 0, (fun x => NormedSpace.exp (ad D.L ℝ x)) '' O ∈ nhdsWithin 1 {g | N.is_good_transform D g}) ∧ ∀ y ∈ D.X,
    (∀ R, IsCompact {g ∈ height_growth_structure D | coercion_difference D y (g *ᵥ y) ≤ R}) ∧ IsPreconnected {g ∈ height_growth_structure D | g *ᵥ y = y} ∧
    (∀ x ∈ D.X, ∃ v ∈ D.pp y, x = NormedSpace.exp (ad D.L ℝ v) *ᵥ y ∧ ∀ t, uniformly_expressible_family D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v) ∧
    ∀ t, structure_involution_properties D t y → ∀ O ∈ nhds (1 : sq_matrix D.n ℝ), ∀ᶠ l in nhds t, N.is_good_transform D l → l * l = 1 → ∃ u ∈ height_growth_structure D ∩ O, l * u = u * t
def ackermann_growth_bounds_3 : Prop := bounded_existence_for_predicate fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < t_pow_r_eq D x y ∧ t_pow_r_eq D x y * (1 + coercion_difference D y x / c) ≤ 1 ∧
  1 ≤ t_pow_r_eq D x y * (1 + coercion_difference D y x) ^ c ∧ (∀ v, evaluation_norm_bound D x v ≤ (1 + √(coercion_difference D y x)) ^ c * evaluation_norm_bound D y v) ∧
  (∀ T : ℝ, (∀ v, evaluation_norm_bound D x v ≤ T * evaluation_norm_bound D y v) → 0 ≤ T → coercion_difference D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.real_quadratic_operator y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (coercion_difference D y x) ∧ evaluation_norm_bound D y y ≤ c ∧
  ∀ v w, evaluation_norm_bound D y (ad D.L ℝ v *ᵥ w) ≤ evaluation_norm_bound D y v * evaluation_norm_bound D y w ∧ (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ w) ^ 2 ≤ evaluation_norm_bound D y v * evaluation_norm_bound D y w
structure matrix_inverse_data (c : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (t : sq_matrix D.n ℝ) (y : vec_2 D.n ℝ) {d : ℕ} (β : (Fin d → ℂ) →L[ℂ] vec_2 D.n ℂ)
    (χ : (Fin d → ℂ) → vec_2 D.n ℝ) : Prop where
  height_range_card : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ
  pt : ∀ a ∈ ball 0 1, χ a ∈ symplectic_structure D t ∧ D.co y (χ a) = β a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ^ 2 ≤ c * coercion_difference D (χ a) (χ b) ∧
    coercion_difference D (χ a) (χ b) ≤ ‖a - b‖ ^ 2
  surj_onto_image : χ 0 = y ∧ ∀ x ∈ symplectic_structure D t, c * coercion_difference D y x < 1 → x ∈ χ '' ball 0 1
  weight_inverse_exists : ∀ a ∈ ball 0 1, χ (-a) = N.coefficient_true_branch D y *ᵥ χ a
def self_referential_bounded_existence_a : Prop := bounded_existence_for_predicate fun c D => ∀ t y, structure_involution_properties D t y → ∃ d ≤ derivation_as_end D, (t = 1 → d = derivation_as_end D) ∧ ∃ β χ, matrix_inverse_data c D t y (d := d) β χ
def packing_bound : Prop := ∀ n (Q : sq_matrix n ℝ) (R : ℝ) (s : Finset (vec_2 n ℝ)), Q.PosDef → 0 ≤ R → (∀ v ∈ s, v ⬝ᵥ Q *ᵥ v ≤ R ^ 2 ∧
  ∀ w ∈ s, v ≠ w → 1 ≤ (v - w) ⬝ᵥ Q *ᵥ (v - w)) → (s.card : ℝ) ≤ (2 * R + 1) ^ n
def main_implication_chain_1_matrix_determinant_diophantine_approximation_3 : Prop := domain_regular_axiom → ackermann_growth_bounds_3 → self_referential_bounded_existence_a → lipschitz_bound_statement
def sum_decay_bound : Prop := bounded_existence_for_predicate fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (vec_2 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ coercion_difference D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ coercion_difference D y y') →
    ∑ y ∈ s, √(t_pow_r_eq D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
def main_implication_chain_2_matrix_determinant_diophantine_approximation_3 : Prop := domain_regular_axiom → ackermann_growth_bounds_3 → packing_bound → sum_decay_bound
def spectral_and_orbit_bound : Prop := uniform_property_wrapper fun c D X => ∀ (M Z : ℕ) y, section_data D Z y → (∃ P : gl_int D.n, ∀ i, evaluation_norm_bound D y (int_to_rat_coe (cast_vec_int_to_rat (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.tag_of M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * coercion_difference D y (multiplicative_action_instance γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + coercion_difference D y (multiplicative_action_instance γ y)) ^ c
def main_implication_chain_3_matrix_determinant_diophantine_approximation : Prop := domain_regular_axiom → ackermann_growth_bounds_3 → sum_decay_bound → spectral_and_orbit_bound → good_data

abbrev bracket_structure (n : ℕ) := Fin n → Fin n → ℝ
def haar_measure_properties (D : data_bundle_almost_complex_lattice_automorphic) (ν : Measure (bracket_structure D.n)) : Prop := ν (height_growth_structure D)ᶜ = 0 ∧ (∀ h ∈ height_growth_structure D, ν.map (fun g => (h * of g : sq_matrix D.n ℝ)) = ν) ∧
  ∀ r > 0, 0 < ν {g | coercion_difference D D.y₀ (of g *ᵥ D.y₀) ≤ r} ∧ ν {g | coercion_difference D D.y₀ (of g *ᵥ D.y₀) ≤ r} < ⊤
def measure_existence : Prop := gl_n_over_l → ∀ D, ∃ ν, haar_measure_properties D ν
def bounded_kernel_degree_bound : Prop := ∀ D ν, haar_measure_properties D ν → ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c,
  let w := fun g : bracket_structure D.n => inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ C * ∫ g, w g ∂ν ∧
    ∫ g in {g | R ≤ k * coercion_difference D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ ε * ∫ g, w g ∂ν
def main_implication_chain_4_matrix_determinant_diophantine_approximation : Prop := domain_regular_axiom → gl_n_over_l → ackermann_growth_bounds_3 → packing_bound → bounded_kernel_degree_bound
def heat_kernel_expansion : Prop := ∀ (e : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ Ψ : (Fin e → ℂ) → ℂ, (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ ε
def type_one_condition (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℝ) : Prop := (∀ i, structure_involution_properties D (t i) D.y₀) ∧ ∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0
def uniform_bound_existence_matrix_determinant_diophantine_approximation_3 : Prop := ∀ D t, type_one_condition D t → ∃ C : ℝ, ∀ᶠ u in nhds (1 : Fin 2 → sq_matrix D.n ℝ), (∀ i, u i ∈ height_growth_structure D) → ∃ x,
  (∀ i, x ∈ (u i *ᵥ ·) '' symplectic_structure D (t i)) ∧ coercion_difference D D.y₀ x ≤ C * ∑ i, coercion_difference D D.y₀ (u i *ᵥ D.y₀)
def uniformly_for_all_pairs (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℝ) (η : ℝ) (k : ℕ)
    (P : ∀ {ι : Type}, (ι → sq_matrix D.n ℝ) → (ι → vec_2 D.n ℝ → ℂ) → vec_2 D.n ℝ → Prop) (r : ℝ) : Prop :=
  ∀ Ω (ι : Type) s l K (f : ι → vec_2 D.n ℝ → ℂ), covering_pair_data D t Ω η (1 / k) s l K →
    (∀ a, D.smooth_decay_condition (f a) ∧ ∀ y ∈ symplectic_structure D (l a), p_adic_norm_formula D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∀ y ∈ D.X, (∀ x, compatible_subring_structure D r x y → x ∈ Ω) → P l f y
def epsilon_approximation_property_matrix_determinant_diophantine_approximation : Prop := ∀ D t η, type_one_condition D t → 0 < η → ∀ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, uniformly_for_all_pairs D t η k (fun l f y => ∀ a b,
  ∀ x ∈ symplectic_structure D (l a), ∀ x' ∈ symplectic_structure D (l b), k ^ 2 * coercion_difference D y x ≤ C → k ^ 2 * coercion_difference D y x' ≤ C →
    ‖matrix_map_subtype D k (f a) y x - matrix_map_subtype D k (f b) y x'‖ ≤ ε) 0
def main_theorem_one : Prop := lie_algebra_padic_definitions → domain_regular_axiom → gl_n_over_l → ackermann_growth_bounds_3 → self_referential_bounded_existence_a → uniform_bound_existence_matrix_determinant_diophantine_approximation_3 → epsilon_approximation_property_matrix_determinant_diophantine_approximation
def base_case_congruence_lift : Prop := ∀ D t η, type_one_condition D t → 0 < η → ∀ R : ℝ, ∃ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, uniformly_for_all_pairs D t η k (fun l f y => ∃ φ,
  holomorphic_extension D y {x ∈ D.X | k * coercion_difference D y x < R} φ ∧ ∀ x ∈ D.X, k * coercion_difference D y x < R → ‖φ x‖ ≤ C ∧
    ∀ a, x ∈ symplectic_structure D (l a) → ‖matrix_map_subtype D k (f a) y x - φ x‖ ≤ ε) 1
def main_theorem_two : Prop := lie_algebra_padic_definitions → domain_regular_axiom → gl_n_over_l → ackermann_growth_bounds_3 → self_referential_bounded_existence_a → heat_kernel_expansion → epsilon_approximation_property_matrix_determinant_diophantine_approximation → base_case_congruence_lift
def polynomial_root_invariance : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c, ∀ Φ : bracket_structure D.n → ℂ, Measurable Φ → (∀ g, ‖Φ g‖ ≤ 1) →
  ∃ u, D.smooth_decay_condition u ∧ ∀ h ∈ height_growth_structure D, p_adic_norm_formula D k u (h *ᵥ D.y₀) ≤ C ∧
    ((∀ g ∈ height_growth_structure D, Φ (h * g : sq_matrix D.n ℝ) = Φ g) → ∀ y ∈ D.X, u (h *ᵥ y) = real_part_of_2i_mu D h y ^ k * u y) ∧ ∀ φ (δ : ℝ),
      holomorphic_extension D D.y₀ {x ∈ D.X | k * coercion_difference D D.y₀ x < R} φ → (∀ g ∈ height_growth_structure D, k * coercion_difference D D.y₀ (g *ᵥ D.y₀) < R →
        ‖Φ (h * g : sq_matrix D.n ℝ) * real_part_of_2i_mu D g D.y₀ ^ k - φ (g *ᵥ D.y₀)‖ ≤ δ) →
      ‖u (h *ᵥ D.y₀) / real_part_of_2i_mu D h D.y₀ ^ k - φ D.y₀‖ ≤ δ + ε * (1 + ‖φ D.y₀‖)
def main_theorem_three : Prop := domain_regular_axiom → gl_n_over_l → ackermann_growth_bounds_3 → measure_existence → bounded_kernel_degree_bound → polynomial_root_invariance
def main_theorem_four : Prop := lie_algebra_padic_definitions → domain_regular_axiom → gl_n_over_l → ackermann_growth_bounds_3 → self_referential_bounded_existence_a → base_case_congruence_lift → polynomial_root_invariance → one_step_reduction

def h_mu_property {n j : ℕ} (Q : sq_matrix n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) : ℝ := (Bᵀ * Q * B).det
def analytic_disc_continuation : Prop := ∀ n j (Q S : sq_matrix n ℝ) (B : Matrix (Fin n) (Fin j) ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  h_mu_property Q B ^ 2 ≤ h_mu_property (Q * S) B * h_mu_property (Q * S⁻¹) B ∧ (h_mu_property (Q * S) B * h_mu_property (Q * S⁻¹) B ≤ h_mu_property Q B ^ 2 → ∃ A : sq_matrix j ℝ, S * B = B * A)
def entropy_bound_m {n : ℕ} (Q : sq_matrix n ℝ) (j : ℕ) : ℝ := ⨅ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j}, h_mu_property Q (B.1.map Int.cast)
def matrix_structured_properties : Prop := ∀ n, ∃ c : ℝ, 1 ≤ c ∧ ∀ Q : sq_matrix n ℝ, Q.PosDef → ∃ (P : gl_int n) (χ : Fin n → ℝ), Monotone χ ∧
  matrix_quadratic_form_bounds.p_adic_condition c⁻¹ ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * entropy_bound_m Q j ∧
    entropy_bound_m Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : sq_matrix n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → entropy_bound_m Q' j ≤ T ^ j * entropy_bound_m Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        entropy_bound_m Q' j = h_mu_property Q' ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1).submatrix id (Fin.castLE h)))
def spectral_gap_inequality : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (t P : sq_matrix D.n ℝ), structure_involution_properties D t D.y₀ → (∀ W : Submodule ℝ (vec_2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧
  x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P * P = P →
  (∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P) → ∀ c d β χ, matrix_inverse_data c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧
    0 < η ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * transpose_relation D.L ℝ * B = 0 → (∃ A : sq_matrix j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, h_mu_property (D.real_quadratic_operator (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * h_mu_property (D.real_quadratic_operator D.y₀) B ^ (-s : ℝ)
def main_hypothesis_bundle_growth_bounds_and_global_properties : Prop := gl_n_over_l → analytic_disc_continuation → spectral_gap_inequality
def field_adjoin_span_bound_property : Prop := uniform_property_wrapper fun c D X => IsField (Algebra.adjoin ℚ (commutant_of_lie_element D)) ∧ ∃ S : Set (sq_matrix D.n ℤ),
  (Submodule.span ℚ (frobenius_lift_framework.map_int_to_rat '' S) : Set (sq_matrix D.n ℚ)) = commutant_of_lie_element D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    evaluation_norm_bound D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * evaluation_norm_bound D y v
def main_theorem_hypotheses_growth_bounds_and_global_properties : Prop := lie_algebra_padic_definitions → domain_regular_axiom → gl_n_over_l → ackermann_growth_bounds_3 → self_referential_bounded_existence_a → matrix_structured_properties → spectral_gap_inequality → field_adjoin_span_bound_property → number_field_height_bounds_2

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
