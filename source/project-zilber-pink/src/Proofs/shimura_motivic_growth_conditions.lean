import Proofs.orbit_growth_bounds
import Proofs.matrix_poly_decomposition

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open theta_series_lie_algebra (co extended_siegel_domain at_5 coefficient_sum_type)
open approximation_growth_bounds (complex_structure_matrix E growth_param_conditions)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)

def imaginary_part_det {g r : ℕ} (T : triplet_structure (g + r)) : ℝ := ((theta_series_lie_algebra.delta_i T).map im).det
structure period_structure_conditions (g r M a b : ℕ) : Prop where
  law : 0 < a ∧ ∀ β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, theta_series_lie_algebra.fixes_low_vectors β ∧ ∀ T ∈ extended_siegel_domain g r, ∃ s : ℂ, co M (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 T) = s • co M T ∧
    s ^ (2 * a) = (matrix_quadratic_form_bounds.den β.1 T).det ^ a
  low : ∃ C : ℝ, ∀ T ∈ extended_siegel_domain g r, 1 ≤ C * (‖co M T‖ ^ 4 * imaginary_part_det T)
  grow_function : ∀ T₁ ∈ extended_siegel_domain g r, ∃ k ≤ b, ∃ h : MvPolynomial (coefficient_sum_type g r M) ℂ, h.IsHomogeneous k ∧ eval (co M T₁) h ≠ 0 ∧ ∃ C : ℝ,
    ∀ T ∈ extended_siegel_domain g r, ∀ i j, Real.exp |(at_5 T i j).im| * ‖eval (co M T) h‖ ≤ C * ‖co M T‖ ^ k
  construct_lattice_data : ∀ T₁ ∈ extended_siegel_domain g r, ∃ U : Finset (matrix_quadratic_form_bounds.separating_model_data g M), U.card ≤ b ∧ ∏ c ∈ U, co M T₁ (none, c) ≠ 0 ∧ ∀ (m : ℕ) (A : ℝ), ∃ C : ℝ,
    ∀ T ∈ extended_siegel_domain g r, (∀ i j, |(at_5 T i j).im| ≤ A) → (‖∏ c ∈ U, co M T (none, c)‖ * ‖co M T‖ ^ m) ^ 4 * imaginary_part_det T ^ (U.card + m) ≤ C
structure poly_degree_bound_structure (D : data_bundle_almost_complex_lattice_automorphic) {κ : Type} [Fintype κ] (t : vec_2 D.n ℝ → κ → ℂ) (Λ : Set (gl_int D.n)) (a j b : ℕ) (𝒥 : vec_2 D.n ℝ → ℂ) : Prop where
  jet_implies : 0 < a ∧ 0 < j ∧ D.smooth_decay_condition 𝒥 ∧ ∀ i, D.smooth_decay_condition (t · i)
  law : ∀ δ ∈ Λ, almost_complex_lattice_automorphic.preserves_structure D.L D.y₀ δ ∧ ∀ y ∈ D.X, ∃ s : ℂ, t (multiplicative_action_instance δ y) = s • t y ∧ s ^ a * 𝒥 (multiplicative_action_instance δ y) = D.twisted_determinant (integer_cast_bound_at_level D δ) y ^ j * 𝒥 y
  low : ∃ C : ℝ, ∀ y ∈ D.X, 1 ≤ C * (‖t y‖ ^ (2 * a) * (‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ j))
  construct_lattice_data : ∀ y₁ ∈ D.X, ∃ k ≤ b, ∃ h : MvPolynomial κ ℂ, h.IsHomogeneous k ∧ eval (t y₁) h ≠ 0 ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ y ∈ D.X,
    (‖eval (t y) h‖ * ‖t y‖ ^ m) ^ (2 * a) * (‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ j) ^ (k + m) ≤ C
section
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
structure motivic_polynomial_invariant (q : ℕ) (s : MvPolynomial (Fin n × Fin (good_dim D μ₀)) ℂ) : Prop where
  le : 0 < q ∧ q ≤ r + 1
  wt : ∀ (F : Matrix _ _ ℂ) (u : sq_matrix (good_dim D μ₀) ℂ), e2_matrix_product s (F * u) = u.det ^ q * e2_matrix_product s F
  ne : ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → e2_matrix_product s (of F) ≠ 0
  law : ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → ∀ (γ : gl_int n) (β : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n), theta_series_lie_algebra.fixes_low_vectors β → almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ →
    e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * matrix_quadratic_form_bounds.omega_is_good β.1 = matrix_quadratic_form_bounds.omega_is_good β.1 * e.ρ x) →
    ∀ μ' ∈ affine_set D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = map_submodule_by_linear β δ (e.σ μ') ∧
      e2_matrix_product s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (matrix_quadratic_form_bounds.den β.1 (e.σ μ').1).det * B.D.twisted_determinant (integer_cast_bound_at_level B.D δ) (e.σ μ').2 ^ q = e2_matrix_product s (of F)
  idx : ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → ∀ t ∈ to_onnf_abbrev D.L D.w ℂ 2, e2_matrix_product s ((1 + ad D.L ℂ t)ᵀ * of F) = e2_matrix_product s (of F)
  nm : ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → ∀ a, preserves_structure D μ₀ a → ∀ μ' ∈ affine_set D μ₀, μ = a.map ofReal *ᵥ μ' →
    ‖e2_matrix_product s ((a.map ofReal)ᵀ * of F)‖ ^ 2 * (imaginary_part_det (e.σ μ').1 * inner_product_of_Z_up B.D (e.σ μ').2 ^ q) =
      ‖e2_matrix_product s (of F)‖ ^ 2 * (imaginary_part_det (e.σ μ).1 * inner_product_of_Z_up B.D (e.σ μ).2 ^ q)
def Lw (M : ℕ) (Λ : Set (gl_int B.D.n)) (Γ : Subgroup (gl_int n)) : Prop := ∀ γ ∈ Γ, preserves_structure D μ₀ (γ.1.map Int.cast) ∧ ∃ β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∃ δ ∈ Λ,
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * matrix_quadratic_form_bounds.omega_is_good β.1 = matrix_quadratic_form_bounds.omega_is_good β.1 * e.ρ x
def diophantine_approximation_data_diophantine_homogeneous_fraction_bounds (b : ℕ) : Prop := n ≤ b ∧ r ≤ b ∧ (∀ i p p', fast_growing_bounds_algebraic.rational_bounded_by b (e.ρ (Pi.single i 1) p p')) ∧ ∀ t ∈ to_onnf_abbrev D.L D.w ℝ 2, ∀ A : ℝ,
  0 ≤ A → (∀ p p', |∑ i, t i * (e.ρ (Pi.single i 1) p p' : ℝ)| ≤ A) → ∀ i, |t i| ≤ b * A
def matrix_entrywise_analytic_complex_structure_analytic_matrices (W : Set (B.P r)) (u : B.P r → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → B.P r) v,
  AnalyticAt ℂ (fun v => to_lex_ordering (Φ v)) v → (∀ᶠ v in 𝓝 v, Φ v ∈ W) → AnalyticAt ℂ (fun v => u (Φ v)) v
end
def height_bound_condition_valuation_equivalence_asymptotics {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (k : ℕ) (u : A → ℂ) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ k * u x) ∧ ∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ k
def uniformly_for_all_pairs (Q : ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (g r : ℕ) (B : augmented_filter_structure g) (𝔲 : theta_series_lie_algebra.Sub r) (_ : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (gl_int n) → ℕ → Prop) : Prop :=
  universal_tuple_predicate fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (t : _ → κ → ℂ) Λ Γ a a' j b 𝒥, growth_param_conditions b → a ≤ b → a' ≤ b → j ≤ b → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e b →
    period_structure_conditions g r M a b → poly_degree_bound_structure B.D t Λ a' j b 𝒥 → Lw e M Λ Γ → Q n D μ₀ g r B 𝔲 e _ (slice_by_index (co M) t) Γ b
def m_def_14 : Prop := universal_tuple_predicate fun _ _ _ _ _ _ _ e => ∃ q s, motivic_polynomial_invariant e q s
def def_approximation_existence_bounded_height_polynomials_and_eigenform_existence : Prop := ∀ g M r R, good_triples_height.OpSubgroupStructure 9 g M → good_triples_height.size_bound_condition_good_triples_height g r M R → ∃ a ≤ E 1 R, period_structure_conditions g r M a (E 1 R)
def def_covering_existence : Prop := uniform_bound_with_transfer fun _ _ _ _ _ B _ _ g' τ M R => ∃ a ≤ E 1 (R + M), ∃ j ≤ E 1 (R + M), ∃ 𝒥,
  poly_degree_bound_structure B.D (fun y => matrix_quadratic_form_bounds.rational_theta_series M (τ y)) {δ | ∃ δ' ∈ matrix_quadratic_form_bounds.lift_matrix_invariance g' M, fast_growing_bounds_algebraic.B.gamma_delta_compatibility τ δ δ'} a j (E 1 (R + M)) 𝒥 ∧ ∀ y ∈ B.D.X, τ y ∈ matrix_quadratic_form_bounds.symm_implies g'
def def_growth_condition : Prop := universal_tuple_predicate fun _ _ _ _ _ _ _ e => ∀ R, good_parameters_condition e R → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e (E 3 R)
def def_vanishing_condition : Prop := uniformly_for_all_pairs fun _ D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ (P : MvPolynomial κ ℂ), complex_structure_matrix Set.univ δ P →
  involutive_structure D.bot_2 μ₀ Γ (E 2 (δ + b)) {μ ∈ affine_set D μ₀ | eval (Θ (e.σ μ)) P = 0}
def m_def_13 : Prop := uniformly_for_all_pairs fun _ D μ₀ _ _ _ _ e _ _ Θ Γ b =>
  (∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, valid_params_probabilistic_independence_bounds (Θ (e.σ μ)) (Θ (e.σ μ')) → ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) →
  ∀ δ, ∀ F ∈ approximation_class_diophantine_approximation_bounds_8 D.bot_2 μ₀ Γ δ, ∀ μ₁ ∈ affine_set D μ₀, F μ₁ ≠ 0 → ∃ k u, 0 < k ∧ k ≤ E 1 (δ + b) ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices (e.σ '' affine_set D μ₀) u ∧
    height_bound_condition_valuation_equivalence_asymptotics (e.σ '' affine_set D μ₀) Θ k u ∧ u (e.σ μ₁) ≠ 0 ∧ ∀ μ ∈ affine_set D μ₀, F μ = 0 → u (e.σ μ) = 0
def uniqueness_via_bilinear_form : Prop := ∀ g r M (B : augmented_filter_structure g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) c h_main_conditions b_element 𝒯 (l : B.L r) x Δ k u, 0 < M → 3 ∣ M →
  theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c h_main_conditions → B.D.Base M θ b_element → matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (B.X r) (slice_by_index (co M) θ) 𝒯 → compatible_tau_lie l x →
  matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (matrix_quadratic_form_bounds.F.theta_specialization (slice_by_index (co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) → fast_growing_bounds_algebraic.B.approximation_structure_probabilistic_independence_bounds (shifted_set l x) (slice_by_index (co M) θ) Δ → 0 < k → matrix_entrywise_analytic_complex_structure_analytic_matrices (shifted_set l x) u →
  height_bound_condition_valuation_equivalence_asymptotics (shifted_set l x) (slice_by_index (co M) θ) k u → ∀ p ∈ shifted_set l x, u p ≠ 0 → ∃ P, complex_structure_matrix Set.univ (Δ * k) P ∧ eval (slice_by_index (co M) θ p) P ≠ 0 ∧
    ∀ z ∈ shifted_set l x, u z = 0 → eval (slice_by_index (co M) θ z) P = 0
def theta_submodule : Prop := uniform_bound_with_transfer fun _ D μ₀ _ _ _ _ e _ τ _ R => ∃ 𝔥, theta_series_lie_algebra.good_sequence_properties 𝔥 (reindexed_product_function e τ μ₀) ∧ theta_series_lie_algebra.spectral_gap_data 𝔥 (E 2 R) ∧ theta_series_lie_algebra.shifted_set 𝔥 (reindexed_product_function e τ μ₀) = reindexed_product_function e τ '' affine_set D μ₀
def def_main_theorem_part1 : Prop := def_approximation_existence_bounded_height_polynomials_and_eigenform_existence → def_covering_existence → def_growth_condition → def_vanishing_condition → ∀ F, fast_growing_bounds_algebraic.fast_growing_structure F → backward_bound_from_compatible_group F
def def_main_theorem_part2 : Prop := def_approximation_existence_bounded_height_polynomials_and_eigenform_existence → def_covering_existence → def_growth_condition → m_def_13 → uniqueness_via_bilinear_form → theta_submodule → ∀ F, fast_growing_bounds_algebraic.fast_growing_structure F → forward_bound_from_compatible_group F
end diophantine_approximation_bounds_7.direct_sum_decomposition
