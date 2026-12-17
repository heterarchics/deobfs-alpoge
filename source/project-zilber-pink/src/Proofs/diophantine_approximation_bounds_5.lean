import Proofs.bounded_integral_elements
import Proofs.descent_approximation
import Proofs.uniform_span_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.conjecture_hypothesis_coercions
open Matrix Complex MvPolynomial
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
open descent_approximation_framework (pair_nb_condition nondegenerate_shift)
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex rational_theta_series tau_matrix toR omega_is_good anti_commutes_with_J chain_threshold_structure)

def global_element_property : Prop := ∀ g, chain_threshold_structure fun M => ∀ τ ∈ symm_implies g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (σ ∘ rational_theta_series M τ) → ∀ i j,
    σ (rational_theta_series (M * N) τ i / rational_theta_series (M * N) τ j) ∈ T
def structure_ambient_group_axioms {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := W.structure_ambient_group_axioms X B k a b ∧
  ∀ y ∈ X, ∀ (l : ℂ) (β : ℝ), (∀ i, bounded_integral_element_conjecture_hypothesis_coercions β (l * b y i)) → bounded_integral_element_conjecture_hypothesis_coercions (B + k * β) (l ^ k * a y)
section
variable {A κ : Type} (X : Set A)
structure theta_function_properties_trace_identities_and_valuation_bounds (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  divisor_x_is_variable : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  special_mu_set : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
end
def definable_lattice_transfer : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → theta_function_properties_trace_identities_and_valuation_bounds X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, is_good_basis X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    bounded_integral_element_conjecture_hypothesis_coercions ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ structure_ambient_group_axioms X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
def quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∃ c : ℕ, ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → nonvanishing_up_to_scalar B (matrix_quadratic_form_bounds.rational_theta_series M τ) →
  nonvanishing_up_to_scalar ((B + N + 2) ^ c) (matrix_quadratic_form_bounds.rational_theta_series (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    nonvanishing_up_to_scalar ((B + N + 2) ^ c) (Sum.elim (fun i => matrix_quadratic_form_bounds.rational_theta_series M (matrix_quadratic_form_bounds.mobius_transform_matrix_quadratic_form_bounds α τ) i ^ 2)
      fun i => ((map_ofReal_formula α).toBlocks₂₁ * τ + (map_ofReal_formula α).toBlocks₂₂).det * matrix_quadratic_form_bounds.rational_theta_series M τ i ^ 2)
def submodule_membership_bound_matrix_determinant_diophantine_approximation : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∃ c : ℕ, ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, ∀ (N : ℕ) (U : Set (matrix_quadratic_form_bounds.matrix_over g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ matrix_quadratic_form_bounds.cast_to_complex τ * A.map Int.cast = A.map Int.cast * matrix_quadratic_form_bounds.cast_to_complex τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  matrix_quadratic_form_bounds.cast_to_complex τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → nonvanishing_up_to_scalar ((N + 2) ^ c) (matrix_quadratic_form_bounds.rational_theta_series M τ)
def def_conjecture_hypothesis_coercions_4 : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ τ ∈ symm_implies g, ∀ τ' ∈ symm_implies g, ∀ φ (N : ℕ) (B : ℝ) (Λ : triplet_structure g), 0 ≤ B → delta_approximation_relation N τ τ' φ →
  tau_matrix τ' * map_ofReal_formula φ = Λ * tau_matrix τ → nonvanishing_up_to_scalar B (rational_theta_series M τ) →
    nonvanishing_up_to_scalar ((B + N + 2) ^ c) (Sum.elim (fun i => rational_theta_series M τ i ^ 2) fun i => Λ.det * rational_theta_series M τ' i ^ 2)
def bounded_skew_adjoint_approximation : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : sq_matrix m ℝ) (U : Set (sq_matrix m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds u)ᵀ * Q = -(Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, bounded_integral_element_conjecture_hypothesis_coercions (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
section
variable {g : ℕ} (D : data_bundle_almost_complex_lattice_automorphic) (τ : vec_2 D.n ℝ → triplet_structure g)
def height_bound_sum_elim (B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀) (p b : ℕ) (𝒥 : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := nonvanishing_up_to_scalar B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (derivation_as_end D)) ℤ // ∀ j, evaluation_norm_bound D y (int_to_real_matrix_map (Sᵀ j)) ≤ T} => 𝒥 y * conditional_select D B₀ y S ^ p)
  fun S : {S : Matrix (fin_g_coproduct g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * cast_to_complex (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    embed_to_r_vector (τ y) S ^ b)
variable (M p b : ℕ) (𝒥 : vec_2 D.n ℝ → ℂ) (Γ : Subgroup (gl_int D.n)) (B c : ℕ)
def embedding_data_multivariate_system_framework : Prop := ∀ γ ∈ Γ, ∀ T y, multiplicative_submultiplicative D T y →
  nonvanishing_up_to_scalar ((B + T + 2) ^ c) (Sum.elim (trace_sequence D τ M b 𝒥 (multiplicative_action_instance γ y)) (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p • trace_sequence D τ M b 𝒥 y))
def analytic_set_structure (l : sq_matrix D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : vec_2 D.n ℝ → Fin m → ℂ,
  Span D (symplectic_structure D (over_morphism_component_properties l)) (poly_degree_bound_structure D Γ l (p * k)) φ ∧ ∀ T y, integrality_conditions_main l y = y → multiplicative_submultiplicative D T y →
    nonvanishing_up_to_scalar ((B + T + k + 2) ^ c) (Sum.elim (fun i => trace_sequence D τ M b 𝒥 y i ^ k) (φ y))
end
def nonvanishing_scalar_existence : Prop := ∀ p b, universal_analytic_vector_field_property fun c _ D _ l _ τ B => ∀ 𝒥 B₀, matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀ → section_retraction_structure D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, integrality_conditions_main l y = y → multiplicative_submultiplicative D T y → ∀ T' ≥ (B + T + 2) ^ c, height_bound_sum_elim D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def homogeneous_polynomial_division : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  theta_function_properties_trace_identities_and_valuation_bounds X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → analytic_local_parametrization X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def inductive_span_step : Prop := ∀ g, chain_threshold_structure fun M => ∀ q p b c₁, 0 < b → theta_transformation_determinant_condition g M b → simplified_uniform_bound fun c D B _ t => ∀ r τ 𝒥 Γ k,
  transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → section_retraction_structure D 1 τ p b 𝒥 → filtration_pair D Γ B → embedding_data_multivariate_system_framework D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, morphism_data_spectral_diophantine_framework D B' (t i) l → analytic_set_structure D τ M p b 𝒥 Γ (B + B') c₁ l k) → analytic_set_structure D τ M p b 𝒥 Γ B c 1 k
def uniform_span_bound : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∀ D₀ n q p b c₁, irreducibility_and_nonzero D₀ → growth_param_conditions D₀ → 0 < b → 0 < p → theta_transformation_determinant_condition g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι B B → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → section_retraction_structure D 1 τ p b 𝒥 → filtration_pair D Γ B → d ≤ B →
    good_element_structure_valuation_integral_closure_convergence D 1 τ (fun _ => Γ) D.X d → embedding_data_multivariate_system_framework D τ M p b 𝒥 Γ B c₁ → analytic_set_structure D τ M p b 𝒥 Γ B c 1 k
section
variable (D : data_bundle_almost_complex_lattice_automorphic) (y₀ : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) (η : ℝ) (Γ : Subgroup (gl_int D.n)) (B T k : ℕ)
def compatible_family_truncated_gauge_approximation (β : ℝ) (F : pair_nb_condition D) : Prop := (∀ l x, (∀ i, morphism_data_spectral_diophantine_framework D B (t i) (l i)) → contraction_condition_matrix_determinant_diophantine_approximation D y₀ t η T l x → nonvanishing_up_to_scalar β fun i => F i (l i) x) ∧
  ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∃ (m : ℕ) (φ : vec_2 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (symplectic_structure D (over_morphism_component_properties l)) (poly_degree_bound_structure D Γ l k) φ ∧
    ∀ y, integrality_conditions_main l y = y → multiplicative_submultiplicative D T y → F i l y ≠ 0 ∧ (nonvanishing_up_to_scalar β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, nonvanishing_up_to_scalar β ![F i (map_int_to_rat γ * l * map_int_to_rat γ⁻¹) (multiplicative_action_instance γ y), D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * F i l y]
end
def linear_independent_span_extension : Prop := ∀ η > 0, simplified_uniform_bound fun c D X y₀ t => ∀ Γ Y B k β F, filtration_pair D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  compatible_family_truncated_gauge_approximation D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (poly_degree_bound_structure D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ nondegenerate_shift D Γ w v ∧ ∀ l y, morphism_data_spectral_diophantine_framework D B (t 0) l → integrality_conditions_main l y = y → multiplicative_submultiplicative D B y → v y ≠ 0 →
      nonvanishing_up_to_scalar ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def galois_conjugate_height_transfer : Prop := ∀ g, chain_threshold_structure fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) l l' r r' τ τ' B B₀ 𝒥 h_j_2 γ φ y, D.n ≤ n → irreducibility_and_nonzero D →
  |(transpose_relation D.L ℤ).det| ≤ (B : ℕ) → matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀ → transfer_structure_embedding_tower_proportionality (g := g) D l r τ B q → transfer_structure_embedding_tower_proportionality D l' r' τ' B q → γ ∈ D.tag_of 3 → integrality_conditions_main l y = y →
  integrality_conditions_main l' (multiplicative_action_instance γ y) = multiplicative_action_instance γ y → multiplicative_submultiplicative D B y → delta_approximation_relation B (τ y) (τ' (multiplicative_action_instance γ y)) φ → 𝒥 y ≠ 0 → h_j_2 (multiplicative_action_instance γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    height_bound_sum_elim D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ height_bound_sum_elim D τ' B₀ p b h_j_2 (multiplicative_action_instance γ y) T ((T + 2) ^ c₁)) →
  nonvanishing_up_to_scalar ((B + 2) ^ c) (Sum.elim (trace_sequence D τ' M b h_j_2 (multiplicative_action_instance γ y)) (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p • trace_sequence D τ M b 𝒥 y))
def existence_of_galois_span_family : Prop := uniform_bound_with_transfer main_hypothesis_bundle_derivations_valuations_frobenius (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, compatible_family_truncated_gauge_approximation D y₀ t τ.2 (D.tag_of M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def linear_independence_span_bound : Prop := uniform_bound_with_transfer main_hypothesis_bundle_derivations_valuations_frobenius (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.symplectic_change_of_basis M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ nondegenerate_shift D (D.tag_of M) w' v ∧ ∀ l y, morphism_data_spectral_diophantine_framework D B (t 0) l → integrality_conditions_main l y = y → multiplicative_submultiplicative D B y → v y ≠ 0 → z y ≠ 0 →
      nonvanishing_up_to_scalar ((X + M + w + B + 2) ^ c) (z y)

end almost_complex_lattice_automorphic.conjecture_hypothesis_coercions
