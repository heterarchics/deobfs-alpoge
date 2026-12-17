import Proofs.diophantine_approximation_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex rational_theta_series tau_matrix toR omega_is_good anti_commutes_with_J chain_threshold_structure)
open MvPolynomial

section
variable {g : ℕ}
def transformed_trace_formula {R : Type} [CommRing R] (A : matrix_over g R) : R := -(J (Fin g) R * Aᵀ * J (Fin g) R * A).trace
def data_structure_height_bounds_and_theta_series_approximation {a b : Type} (N : ℕ) (A : Matrix a b ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
def delta_approximation_relation (N : ℕ) (τ τ' : triplet_structure g) (φ : matrix_over g ℚ) : Prop := φ.det ≠ 0 ∧ data_structure_height_bounds_and_theta_series_approximation N φ ∧ transformed_trace_formula φ ≤ N ∧ toR φ * cast_to_complex τ = cast_to_complex τ' * toR φ
variable (D : data_bundle_almost_complex_lattice_automorphic) (l : sq_matrix D.n ℚ) (r : Fin D.n → matrix_over g ℚ) (τ : vec_2 D.n ℝ → triplet_structure g)
def threshold_count (x : vec_2 D.n ℝ) : matrix_over g ℝ := ∑ k, x k • toR (r k)
structure transfer_structure_embedding_tower_proportionality (B : ℕ) (q : ℚ) : Prop where
  inv : D.matroid_isomorphism D l ∧ l * l = 1 ∧ denominators_bounded_by B l ∧ (∀ k, data_structure_height_bounds_and_theta_series_approximation B (r k)) ∧ 0 < q
  lie : ∀ x x', integrality_conditions_main l x = x → integrality_conditions_main l x' = x' → anti_commutes_with_J (threshold_count D r x) ∧
    threshold_count D r x * threshold_count D r x' - threshold_count D r x' * threshold_count D r x = threshold_count D r (ad D.L ℝ x *ᵥ x')
  exists_commute : ∃ (ζ : matrix_over g ℝ) (Z : Set (matrix_over g ℤ)), ζ ∈ Submodule.span ℝ (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds '' Z) ∧ (∀ A ∈ Z, transformed_trace_formula A ≤ B ∧ anti_commutes_with_J A ∧
    (∀ A' ∈ Z, A * A' = A' * A) ∧ ∀ x, integrality_conditions_main l x = x → matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds A * threshold_count D r x = threshold_count D r x * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds A) ∧
      ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), τ y ∈ symm_implies g ∧ cast_to_complex (τ y) = (2 : ℝ) • threshold_count D r y + ζ
  main_result_step_one : ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ∀ v, integrality_conditions_main l v = v → (v ∈ D.pp y → (threshold_count D r v ^ 2).trace = q * evaluation_norm_bound D y v) ∧
    (ad D.L ℝ y *ᵥ v = 0 → -(threshold_count D r v ^ 2).trace ≤ B * evaluation_norm_bound D y v)
structure section_retraction_structure (p b : ℕ) (𝒥 : vec_2 D.n ℝ → ℂ) : Prop where
  jet_implies : D.smooth_decay_condition 𝒥 ∧ ∀ i j, ∃ f, D.smooth_decay_condition f ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), τ y i j = f y
  p_adic_norm_formula : ∃ C > 0, ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ p = C * ((τ y).map im).det ^ b
  eqv : ∀ γ ∈ D.tag_of 3, ∀ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, matrix_quadratic_form_bounds.approx_mod_integer 3 δ.1 1 → map_int_to_rat γ * l = l * map_int_to_rat γ → (∀ y ∈ symplectic_structure D (over_morphism_component_properties l), τ (multiplicative_action_instance γ y) = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ y)) →
    ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), 𝒥 (multiplicative_action_instance γ y) * (matrix_quadratic_form_bounds.den δ.1 (τ y)).det ^ b = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p * 𝒥 y
def conditional_select (B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀) (y : vec_2 D.n ℝ) (S : Matrix (Fin D.n) (Fin (derivation_as_end D)) ℤ) : ℂ :=
  Matrix.det ((S.map (Int.cast : ℤ → ℂ))ᵀ * transpose_relation D.L ℂ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set D B₀ y :)
def embed_to_r_vector (σ : triplet_structure g) (S : Matrix (fin_g_coproduct g) (Fin g) ℤ) : ℂ := Matrix.det (tau_matrix σ * S.map (Int.cast : ℤ → ℂ) :)
def height_bound_sum_elim (B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀) (p b : ℕ) (𝒥 : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := nonvanishing_up_to_scalar B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (derivation_as_end D)) ℤ // ∀ j, evaluation_norm_bound D y (int_to_real_matrix_map (Sᵀ j)) ≤ T} => 𝒥 y * conditional_select D B₀ y S ^ p)
  fun S : {S : Matrix (fin_g_coproduct g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * cast_to_complex (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    embed_to_r_vector (τ y) S ^ b)
def good_element_structure_valuation_integral_closure_convergence (Γ : ℕ → Subgroup (gl_int D.n)) (A : Set (vec_2 D.n ℝ)) (d : ℕ) : Prop := 0 < d ∧ ∀ N, 0 < N → 3 ∣ N → ∀ x ∈ A, ∀ x' ∈ A,
  ∀ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, matrix_quadratic_form_bounds.approx_mod_integer (d * N) δ.1 1 → τ x' = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ x) → ∃ γ ∈ Γ N, map_int_to_rat γ * l = l * map_int_to_rat γ ∧ multiplicative_action_instance γ '' A = A ∧
    multiplicative_action_instance γ x = x' ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), τ (multiplicative_action_instance γ y) = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ y)
def trace_sequence (M b : ℕ) (𝒥 : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) (i : matrix_quadratic_form_bounds.separating_model_data g M) : ℂ := 𝒥 y * rational_theta_series M (τ y) i ^ (2 * b)
end
def theta_transformation_determinant_condition (g M b : ℕ) : Prop := ∀ (δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) (s : ℂ), ∀ τ ∈ symm_implies g, δ ∈ matrix_quadratic_form_bounds.lift_matrix_invariance g M → rational_theta_series M (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 τ) = s • rational_theta_series M τ →
  s ^ (2 * b) = (matrix_quadratic_form_bounds.den δ.1 τ).det ^ b
def universal_analytic_vector_field_property (P : ℕ → ℚ → ∀ (D : data_bundle_almost_complex_lattice_automorphic) {g : ℕ}, sq_matrix D.n ℚ → (Fin D.n → matrix_over g ℚ) → (vec_2 D.n ℝ → triplet_structure g) → ℕ → Prop) : Prop :=
  ∀ n g q, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) l r τ B, D.n ≤ n → irreducibility_and_nonzero D → |(transpose_relation D.L ℤ).det| ≤ (B : ℕ) → transfer_structure_embedding_tower_proportionality (g := g) D l r τ B q → P c q D l r τ B

def symmetric_nonempty_conjecture : Prop := ∀ g, chain_threshold_structure fun M => (∃ b > 0, theta_transformation_determinant_condition g M b) ∧ ∀ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, matrix_quadratic_form_bounds.approx_mod_integer (2 * M ^ 2) δ.1 1 → δ ∈ matrix_quadratic_form_bounds.lift_matrix_invariance g M
def symplectic_theta_algebraic_relation : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
  ∃ (A : Matrix (matrix_quadratic_form_bounds.separating_model_data g M) (matrix_quadratic_form_bounds.separating_model_data g (M * N ^ c)) ℂ) (d : ℂ), d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((N + 2) ^ c) d ∧ (∀ i j, bounded_integral_element_conjecture_hypothesis_coercions ((N + 2) ^ c) (A i j)) ∧
    ∀ τ ∈ symm_implies g, ∀ i, d * rational_theta_series M (matrix_quadratic_form_bounds.mobius_transform_matrix_quadratic_form_bounds α τ) i ^ 2 =
      ((map_ofReal_formula α).toBlocks₂₁ * τ + (map_ofReal_formula α).toBlocks₂₂).det * (A *ᵥ rational_theta_series (M * N ^ c) τ) i ^ 2
def theta_series_algebraic_independence : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((N + 2) ^ c) d ∧
  ∀ i, structure_ambient_group_axioms (symm_implies g) ((N + 2) ^ c) 1 (fun τ => d * rational_theta_series (M * N) τ i) (rational_theta_series M)
def implication_chain_theta_to_main : Prop := matrix_quadratic_form_bounds.divisibility_base_property → symplectic_theta_algebraic_relation → theta_series_algebraic_independence → quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation
def def_conjecture_hypothesis_coercions_4 : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ τ ∈ symm_implies g, ∀ τ' ∈ symm_implies g, ∀ φ (N : ℕ) (B : ℝ) (Λ : triplet_structure g), 0 ≤ B → delta_approximation_relation N τ τ' φ →
  tau_matrix τ' * map_ofReal_formula φ = Λ * tau_matrix τ → nonvanishing_up_to_scalar B (rational_theta_series M τ) →
    nonvanishing_up_to_scalar ((B + N + 2) ^ c) (Sum.elim (fun i => rational_theta_series M τ i ^ 2) fun i => Λ.det * rational_theta_series M τ' i ^ 2)
def predicate_b_implies_predicate_c : Prop := quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation → diagonalization_of_integer_matrices → def_conjecture_hypothesis_coercions_4
def monic_polynomial_separation : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ e : sq_matrix m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → denominators_bounded_by B ψ → denominators_bounded_by B ψ⁻¹ → denominators_bounded_by B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (fin_g_coproduct g) (Fin m) ℚ) (σ' : Matrix (Fin m) (fin_g_coproduct g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ data_structure_height_bounds_and_theta_series_approximation ((B + 2) ^ c) σ ∧ data_structure_height_bounds_and_theta_series_approximation ((B + 2) ^ c) σ'
def bounded_skew_adjoint_approximation : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : sq_matrix m ℝ) (U : Set (sq_matrix m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds u)ᵀ * Q = -(Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, bounded_integral_element_conjecture_hypothesis_coercions (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0

def bounded_theta_coordinate_condition : Prop := universal_analytic_vector_field_property fun c _ D g l r τ B => (∀ i j, ∃ f, D.smooth_decay_condition f ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), τ y i j = f y) ∧
  Set.InjOn τ (symplectic_structure D (over_morphism_component_properties l)) ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), (∀ x ∈ symplectic_structure D (over_morphism_component_properties l), ∃ Λ : triplet_structure g, Λ.det ≠ 0 ∧
    tau_matrix (τ x) * (1 + ∑ k, D.co y x k • map_ofReal_formula (r k)) = Λ * tau_matrix (τ y)) ∧ ∀ Z, section_data D Z y → (∃ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, ∀ i j,
      |cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (multiplicative_submultiplicative D Z y → ∃ U : Set (matrix_over g ℤ), cast_to_complex (τ y) ∈ Submodule.span ℝ (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds '' U) ∧
        ∀ A ∈ U, anti_commutes_with_J A ∧ transformed_trace_formula A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
def implication_chain_to_bounded_theta : Prop := matrix_quadratic_form_bounds.self_referential_property → ackermann_growth_bounds_3 → spectral_and_orbit_bound → bounded_rational_solution_existence_bounded_complex_field_properties → bounded_theta_coordinate_condition
def theta_norm_determinant_power_relation : Prop := ∀ n g q, ∃ p b : ℕ, 0 < p ∧ 0 < b ∧ ∀ (D : data_bundle_almost_complex_lattice_automorphic) l r τ B, D.n ≤ n → irreducibility_and_nonzero D → transfer_structure_embedding_tower_proportionality (g := g) D l r τ B q →
  ∃ 𝒥, D.smooth_decay_condition 𝒥 ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ p = ((τ y).map im).det ^ b
def nonvanishing_scalar_existence : Prop := ∀ p b, universal_analytic_vector_field_property fun c _ D _ l _ τ B => ∀ 𝒥 B₀, matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀ → section_retraction_structure D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, integrality_conditions_main l y = y → multiplicative_submultiplicative D T y → ∀ T' ≥ (B + T + 2) ^ c, height_bound_sum_elim D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def implication_chain_to_final_result : Prop := ackermann_growth_bounds_3 → spectral_and_orbit_bound → bounded_rational_solution_existence_bounded_complex_field_properties → h_evaluation_property → fixed_point_approximation_matrix_determinant_diophantine_approximation → bounded_skew_adjoint_approximation → bounded_theta_coordinate_condition → nonvanishing_scalar_existence
def group_action_theta_compatibility : Prop := universal_analytic_vector_field_property fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, filtration_pair D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g,
  matrix_quadratic_form_bounds.approx_mod_integer N δ.1 1 ∧ ∀ y ∈ D.X, τ (multiplicative_action_instance γ y) = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ y)
def group_a_hypothesis_bundle : Prop := ackermann_growth_bounds_3 → spectral_and_orbit_bound → h_evaluation_property → bounded_theta_coordinate_condition → group_action_theta_compatibility
def twist_bound_statement : Prop := ∀ g, chain_threshold_structure fun M => ∀ (D : data_bundle_almost_complex_lattice_automorphic) r τ B q p b 𝒥, irreducibility_and_nonzero D → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → section_retraction_structure D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (rational_theta_series (M * N) (τ y)) P) ∈ D.tempered_analytic_functions) ∧
    ∀ Γ Y k f, filtration_pair D Γ Y → poly_degree_bound_structure D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖trace_sequence D τ M b 𝒥 y‖ ^ k
def boundedness_from_base : Prop := matrix_quadratic_form_bounds.divisibility_base_property → matrix_quadratic_form_bounds.self_referential_property → decomposition_existence_matrix_determinant_diophantine_approximation → spectral_decomposition_property_matrix_determinant_diophantine_approximation → level_raising_bound → bounded_theta_coordinate_condition → twist_bound_statement

def analytic_local_parametrization {A κ : Type} [Fintype κ] (X : Set A) (z : A → κ → ℂ) (e : ℕ) : Prop := ∀ y ∈ X, ∃ Φ : (Fin (e + 1) → ℂ) → κ → ℂ,
  AnalyticAt ℂ Φ 0 ∧ Φ 0 = z y ∧ z y ≠ 0 ∧ Function.Injective (fderiv ℂ Φ 0) ∧ Filter.map Φ (nhds 0) = nhdsWithin (z y)
    {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (z y) P = 0) → eval x P = 0}
def homogeneous_polynomial_division : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  theta_function_properties_trace_identities_and_valuation_bounds X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → analytic_local_parametrization X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def group_c_hypothesis_bundle : Prop := null_space_span_bound_patching_and_fixed_points → definable_lattice_transfer → homogeneous_polynomial_division
def congruence_lifting_property : Prop := ∀ g, chain_threshold_structure fun M => ∀ (D : data_bundle_almost_complex_lattice_automorphic) r τ B q p b 𝒥 Γ Y d, irreducibility_and_nonzero D → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → section_retraction_structure D 1 τ p b 𝒥 →
  theta_transformation_determinant_condition g M b → filtration_pair D Γ Y → good_element_structure_valuation_integral_closure_convergence D 1 τ (fun _ => Γ) D.X d → let z := fun y => rational_theta_series (M * (3 * d)) (τ y)
  analytic_local_parametrization D.X z (derivation_as_end D) ∧ ∀ k f, poly_degree_bound_structure D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧ ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ),
    P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
def group_d_hypothesis_bundle : Prop := matrix_quadratic_form_bounds.divisibility_base_property → symmetric_nonempty_conjecture → matrix_quadratic_form_bounds.master_axioms → matrix_quadratic_form_bounds.axiom_compact_finiteness → bounded_theta_coordinate_condition → group_action_theta_compatibility → twist_bound_statement → dense_matrix_existence → congruence_lifting_property
section
variable {g : ℕ} (D : data_bundle_almost_complex_lattice_automorphic) (τ : vec_2 D.n ℝ → triplet_structure g) (M p b : ℕ) (𝒥 : vec_2 D.n ℝ → ℂ) (Γ : Subgroup (gl_int D.n)) (B c : ℕ)
def embedding_data_multivariate_system_framework : Prop := ∀ γ ∈ Γ, ∀ T y, multiplicative_submultiplicative D T y →
  nonvanishing_up_to_scalar ((B + T + 2) ^ c) (Sum.elim (trace_sequence D τ M b 𝒥 (multiplicative_action_instance γ y)) (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p • trace_sequence D τ M b 𝒥 y))
def analytic_set_structure (l : sq_matrix D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : vec_2 D.n ℝ → Fin m → ℂ,
  Span D (symplectic_structure D (over_morphism_component_properties l)) (poly_degree_bound_structure D Γ l (p * k)) φ ∧ ∀ T y, integrality_conditions_main l y = y → multiplicative_submultiplicative D T y →
    nonvanishing_up_to_scalar ((B + T + k + 2) ^ c) (Sum.elim (fun i => trace_sequence D τ M b 𝒥 y i ^ k) (φ y))
end
def exists_auxiliary_structure : Prop := ∀ g, chain_threshold_structure fun M => ∀ D₀ n q p b c₁, irreducibility_and_nonzero D₀ → growth_param_conditions D₀ → 0 < b → theta_transformation_determinant_condition g M b → ∃ c : ℕ, ∀ D ι r τ B 𝒥 Γ d k,
  irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι B B → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → section_retraction_structure D 1 τ p b 𝒥 → filtration_pair D Γ B → d ≤ B →
  good_element_structure_valuation_integral_closure_convergence D 1 τ (fun _ => Γ) D.X d → embedding_data_multivariate_system_framework D τ M p b 𝒥 Γ B c₁ → analytic_set_structure D τ M p b 𝒥 Γ B c 1 k
def full_hypothesis_bundle_matrix_determinant_diophantine_approximation : Prop := matrix_quadratic_form_bounds.divisibility_base_property → symmetric_nonempty_conjecture → quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation → submodule_membership_bound_matrix_determinant_diophantine_approximation → bounded_theta_coordinate_condition → group_action_theta_compatibility → twist_bound_statement → congruence_lifting_property → homogeneous_polynomial_division → rank_transfer_property → divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation → vanishing_on_threshold_implies_zero → null_space_span_bound_patching_and_fixed_points → exists_auxiliary_structure
def inductive_span_step : Prop := ∀ g, chain_threshold_structure fun M => ∀ q p b c₁, 0 < b → theta_transformation_determinant_condition g M b → simplified_uniform_bound fun c D B _ t => ∀ r τ 𝒥 Γ k,
  transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → section_retraction_structure D 1 τ p b 𝒥 → filtration_pair D Γ B → embedding_data_multivariate_system_framework D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, morphism_data_spectral_diophantine_framework D B' (t i) l → analytic_set_structure D τ M p b 𝒥 Γ (B + B') c₁ l k) → analytic_set_structure D τ M p b 𝒥 Γ B c 1 k

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
