import Proofs.nondegenerate_polynomial

noncomputable section

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic

def to_int_finsupp {r : ℕ} : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r) where
  toFun T := WithLp.toLp 2 fun q => T q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrix_embedding_properties_fock_space_operator_algebra_3 : Prop := ∀ r : ℕ, Function.Bijective (to_int_finsupp (r := r)) ∧ ∀ Y Z : Matrix (Fin r) (Fin r) ℂ,
  ⟪to_int_finsupp Y, to_int_finsupp Z⟫_ℂ = trace (Yᴴ * Z) ∧ ‖to_int_finsupp (Y * Z)‖ ≤ ‖to_int_finsupp Y‖ * ‖to_int_finsupp Z‖ ∧ ‖to_int_finsupp Yᴴ‖ = ‖to_int_finsupp Y‖ ∧
    ‖to_int_finsupp (Y * Z)‖ ^ 2 = ∑ j, squared_norm_vector (Y *ᵥ fun i => Z i j) ∧ (∀ β, squared_norm_vector (Y *ᵥ β) ≤ ‖to_int_finsupp Y‖ ^ 2 * squared_norm_vector β) ∧
      ∀ a : ℝ, (∀ i j, ‖Y i j‖ ≤ a) → ‖to_int_finsupp Y‖ ≤ r * a

def gramian_properties : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (p : ℕ) (x : Fin p → V),
  (0 < gram_determinant_derivation_frame_existence x ↔ LinearIndependent ℂ x) ∧ 0 ≤ gram_determinant_derivation_frame_existence x ∧ gram_determinant_derivation_frame_existence x ≤ ∏ a, ‖x a‖ ^ 2 ∧
  (∀ g : Matrix (Fin p) (Fin p) ℂ, gram_determinant_derivation_frame_existence (fun a => ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * gram_determinant_derivation_frame_existence x) ∧
  (∀ y : Fin p → V, ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 ≤ gram_determinant_derivation_frame_existence x * ∏ a, ‖y a‖ ^ 2) ∧
  (0 < gram_determinant_derivation_frame_existence x → ∃ y : Fin p → V, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range x) ∧
    ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 = gram_determinant_derivation_frame_existence x)

def nearby_commutator_inequality : Prop := ∀ (r : ℕ) (T N U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ), integer_symplectic_pairing T U V ε → Commute T N → 0 ≤ ε →
  ε ≤ 1 → ‖to_int_finsupp T‖ ≤ 1 →
    ‖to_int_finsupp (V * N * Uᴴ)‖ ^ 2 ≤ (1 + 6 * ε + 2 * ‖to_int_finsupp T‖ ^ 4) * ‖to_int_finsupp N‖ ^ 2 - ‖to_int_finsupp (Tᴴ * N - N * Tᴴ)‖ ^ 2

def nilpotent_commutator_lower_bound : Prop := ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ (T : Matrix (Fin r) (Fin r) ℂ) (p : ℕ)
  (N : Fin p → Matrix (Fin r) (Fin r) ℂ), IsNilpotent T → Orthonormal ℂ (fun a => to_int_finsupp (N a)) →
  to_int_finsupp T ∈ Submodule.span ℂ (Set.range fun a => to_int_finsupp (N a)) → c * ‖to_int_finsupp T‖ ^ 2 ≤ ∑ a, ‖to_int_finsupp (Tᴴ * N a - N a * Tᴴ)‖ ^ 2

def determinant_exp_inequality : Prop := ∀ (r p : ℕ) (T U V : Matrix (Fin r) (Fin r) ℂ) (N x : Fin p → Matrix (Fin r) (Fin r) ℂ) (ε : ℝ),
  integer_symplectic_pairing T U V ε → (∀ a, Commute T (N a) ∧ ‖to_int_finsupp (N a)‖ = 1) → 0 ≤ ε → ε ≤ 1 → ‖to_int_finsupp T‖ ≤ 1 →
    ‖(Matrix.of fun a b => ⟪to_int_finsupp (N a), to_int_finsupp (Vᴴ * x b * U)⟫_ℂ).det‖ ^ 2 *
      Real.exp (∑ a, ‖to_int_finsupp (Tᴴ * N a - N a * Tᴴ)‖ ^ 2 - p * (6 * ε + 2 * ‖to_int_finsupp T‖ ^ 4)) ≤ gram_determinant_derivation_frame_existence fun b => to_int_finsupp (x b)

def analytic_log_concavity : Prop := ∀ (p : ℕ) (m : ℂ → Matrix (Fin p) (Fin p) ℂ) (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ C : ℝ),
  (∀ a b, AnalyticAt ℂ (fun t => m t a b) t₀) → 0 < Ψ t₀ → ‖(m t₀).det‖ ^ 2 = Ψ t₀ →
  (∀ᶠ t in 𝓝 t₀, ∃ m' : Matrix (Fin p) (Fin p) ℂ, (∀ a b, ‖m' a b - m t a b‖ ≤ C * ‖t - t₀‖ ^ 3) ∧
    ‖m'.det‖ ^ 2 * Real.exp (κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t) → local_lower_bound_via_analytic Ψ t₀ κ

def representation_curvature_bound : Prop := ∀ (n d r : ℕ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), gauge_frame_existence d r θ →
  ∀ (p : ℕ) (Φ : ℂ → hermitian_complex_structure n) (ξ : Fin p → ℂ → hermitian_complex_structure n) (η : hermitian_complex_structure n) (t₀ : ℂ) (N : Fin p → Matrix (Fin r) (Fin r) ℂ) (κ : ℝ),
    derivation_frame_structure d Φ t₀ → nondegenerate_polynomial (Φ t₀) → (∀ a, derivation_frame_structure d (ξ a) t₀) → coefficientwise_derivative Φ η t₀ →
    0 < gram_determinant_derivation_frame_existence (fun a => to_int_finsupp (θ (Φ t₀) (ξ a t₀))) → (∀ a, ‖to_int_finsupp (N a)‖ = 1 ∧ N a ∈ LinearMap.range (θ (Φ t₀))) →
    ‖(Matrix.of fun a b => ⟪to_int_finsupp (N a), to_int_finsupp (θ (Φ t₀) (ξ b t₀))⟫_ℂ).det‖ ^ 2 = gram_determinant_derivation_frame_existence (fun a => to_int_finsupp (θ (Φ t₀) (ξ a t₀))) →
    κ ≤ ∑ a, ‖to_int_finsupp ((θ (Φ t₀) η)ᴴ * N a - N a * (θ (Φ t₀) η)ᴴ)‖ ^ 2 →
      local_lower_bound_via_analytic (fun t => gram_determinant_derivation_frame_existence fun a => to_int_finsupp (θ (Φ t) (ξ a t))) t₀ κ

def inner_product_continuity : Prop := ∀ (n d r : ℕ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), gauge_frame_existence d r θ →
  ∀ (T : Type) (l : Filter T) (Φ ξ index_map_x : T → hermitian_complex_structure n) (F η η' : hermitian_complex_structure n), nondegenerate_polynomial F → limit_of_homogeneous_family d l Φ F →
    limit_of_homogeneous_family d l ξ η → limit_of_homogeneous_family d l index_map_x η' →
      Tendsto (fun t => ⟪to_int_finsupp (θ (Φ t) (ξ t)), to_int_finsupp (θ (Φ t) (index_map_x t))⟫_ℂ) l (𝓝 ⟪to_int_finsupp (θ F η), to_int_finsupp (θ F η')⟫_ℂ)

def existence_of_compatible_bound : Prop := ∀ (n d r : ℕ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), gauge_frame_existence d r θ →
  ∃ c, admissible_form_structure d r c fun F => to_int_finsupp ∘ₗ θ F

def subharmonic_axioms : Prop := (∀ (Ψ W : ℂ → ℝ) (t : ℂ) (κ κ' : ℝ), local_lower_bound_via_analytic Ψ t κ → local_lower_bound_via_analytic W t κ' →
    local_lower_bound_via_analytic (fun s => Ψ s * W s) t (κ + κ')) ∧
  (∀ (Ψ : ℂ → ℝ) (t : ℂ) (κ : ℝ), local_lower_bound_via_analytic Ψ t κ → IsLocalMax Ψ t → κ ≤ 0) ∧
  ∀ (t₀ t : ℂ) (R : ℝ), ‖t - t₀‖ < R →
    local_lower_bound_via_analytic (fun s => (R ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) t (-(2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2))

def subharmonic_global_bound : Prop := ∀ (Ψ : ℂ → ℝ) (t₀ : ℂ) (R c : ℝ), 0 < c → ContinuousOn Ψ (Metric.ball t₀ R) →
  (∀ t ∈ Metric.ball t₀ R, 0 < Ψ t → local_lower_bound_via_analytic Ψ t (c * Ψ t)) →
    ∀ t ∈ Metric.ball t₀ R, c * Ψ t ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def Liouville : Prop := ∀ (Ψ : ℂ → ℝ) (B : ℝ), Continuous Ψ → (∀ t, 0 ≤ Ψ t ∧ Ψ t ≤ B) →
  (∀ t, 0 < Ψ t → local_lower_bound_via_analytic Ψ t 0) → ∀ s t, Ψ s = Ψ t

variable {n : ℕ}

def boundedness_condition_fock_space_operator_algebra (d r : ℕ) (c : ℝ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop :=
  ∀ (Φ : ℂ → hermitian_complex_structure n) (η : hermitian_complex_structure n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, periodicity_data d (Φ s)) →
    t ∈ Metric.ball t₀ R → coefficientwise_derivative Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def norm_bound_on_ball : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  admissible_form_structure d r c θ → boundedness_condition_fock_space_operator_algebra d r c θ

def norm_invariance_under_gauge : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  admissible_form_structure d r c θ → boundedness_condition_fock_space_operator_algebra d r c θ → ∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (F ξ : hermitian_complex_structure n),
    (∀ i j, Differentiable ℂ fun t => g t i j) → (∀ t, IsUnit (g t)) → periodicity_data d F → ξ.IsHomogeneous d →
      ‖θ (subst (g 1) F) (subst (g 1) ξ)‖ = ‖θ (subst (g 0) F) (subst (g 0) ξ)‖

def equivariance_preserving : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  admissible_form_structure d r c θ → boundedness_condition_fock_space_operator_algebra d r c θ → ∀ (F ξ index_map_x : hermitian_complex_structure n) (g : GL (Fin n) ℂ), periodicity_data d F → ξ.IsHomogeneous d →
    index_map_x.IsHomogeneous d → ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val index_map_x)⟫_ℂ = ⟪θ F ξ, θ F index_map_x⟫_ℂ

def system_compactness_condition : Prop := ∀ (n d : ℕ) (Φ : ℕ → hermitian_complex_structure n) (g : ℕ → GL (Fin n) ℂ) (F G : hermitian_complex_structure n), 3 ≤ d → nondegenerate_polynomial F →
  nondegenerate_polynomial G → limit_of_homogeneous_family d atTop Φ F → limit_of_homogeneous_family d atTop (fun k => subst (g k).val (Φ k)) G →
    ∃ g₀ : GL (Fin n) ℂ, G = subst g₀.val F

def Lift : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (F : hermitian_complex_structure n), 1 ≤ d →
  admissible_form_structure d r c θ → periodicity_data d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ G ξ : hermitian_complex_structure n, G.IsHomogeneous d → size (G - F) < δ →
    ξ.IsHomogeneous d → ∃ Y : Matrix (Fin n) (Fin n) ℂ, size (ξ + ∑ i, ∑ j, Y i j • (X j * pderiv i G)) ≤ C * ‖θ G ξ‖

def analytic_continuation_bound_fock_space_operator_algebra : Prop := ∀ (n d : ℕ) (F : hermitian_complex_structure n), 3 ≤ d → periodicity_data d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
  ∀ (Φ : ℂ → hermitian_complex_structure n) (a : ℂ) (ρ : ℝ) (g : GL (Fin n) ℂ), map_into_cone d Φ → ‖a‖ < 1 → size (subst g.val (Φ 0) - F) ≤ ρ →
    ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖)) < δ →
      ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ a) - F) ≤ ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖))

structure parameterized_hypothesis_scheme : Prop where
  ackermann_13 : pair_sum_zero_structure
  weighted_summable_submodule : exists_fock_space_realization
  zmod_two : fock_realization_uniqueness
  uniform_scaling_bound : fock_implies_ccr
  surjectivity_from_section : fock_implies_projection_approximation
  compactness_and_coefficient_bounds : fock_implies_bounded_orbit_convergence_fock_space_operator_algebra_2
  prime_ideal_from_open_set : decomposition_data_ball_containment_transcendence
  clifford_algebra_representations : exists_orthogonal_nilpotent_pair
  isderm_structure_2 : pair_sum_zero_structure → exists_fock_space_realization → fock_realization_uniqueness → fock_implies_ccr → fock_implies_projection_approximation → fock_implies_bounded_orbit_convergence_fock_space_operator_algebra_2 → decomposition_data_ball_containment_transcendence → exists_orthogonal_nilpotent_pair → exists_presentation_x
  ideal_dimension_formula : elliptic_regularity_estimate
  G2 : kahler_decomposition_exists
  poly_q : witt_vector_bounded_forms
  lie_adjoint_and_bilinear_forms : witt_vector_bounded_forms → perturbation_solvability
  matrix_bound_from_data : witt_vector_bounded_forms → solution_norm_estimate
  least_value_vanishing : witt_vector_bounded_forms → inner_product_approximation_bound_fock_space_operator_algebra
  e_two_arg_function : coefficient_height_control
  A1 : coefficient_height_control → bounded_multilinear_analytic
  A2 : nondegenerate_implies_isolated_zero
  coeff_map_ideal_image : coefficient_height_control → nondegenerate_implies_isolated_zero → perturbation_derivative_bound
  rational_or_closure_prop : coefficient_height_control → nondegenerate_implies_isolated_zero → local_invariant_is_global
  etale_subring_valuation : subst_properties
  height_bound_thue_siegel : coefficient_height_control → subst_properties → subst_analytic_limit_properties
  holomorphic_approximation : perturbation_derivative_bound → weighted_bound_with_powers
  K1 : entropy_admissibility
  K2 : entropy_admissibility → all_models_satisfy_leibniz_rule
  base_case_prop : entropy_admissibility → all_models_satisfy_leibniz_rule → kahler_pair_anticommutation_holds_for_all_models
  residue_ring_homomorphism : entropy_admissibility → nonvanishing_conjecture
  weighted_finsupp_sum_def : height_bound_system
  E2 : entropy_admissibility → monomial_inner_product_formula
  lie_adjugation_intertwining : entropy_admissibility → height_bound_tower_estimates
  weight_decomposition_proximity : entropy_admissibility → height_bound_system → monomial_inner_product_formula → height_bound_tower_estimates → polynomial_norm_transfer_inequality
  valuation_integrality_spectral : entropy_admissibility → all_models_satisfy_leibniz_rule → kahler_pair_anticommutation_holds_for_all_models → weighted_bound_with_powers → polynomial_norm_transfer_inequality → boundedness_implies_weighted_bound_for_all_models
  E6 : entropy_admissibility → coefficient_height_control → separating_polynomial_property_bounded_degree_variety_conjectures
  E7 : entropy_admissibility → kahler_pair_anticommutation_holds_for_all_models → elliptic_regularity_estimate → kahler_decomposition_exists → existence_of_operator_pair
  height_bound_implications : entropy_admissibility → pair_sum_zero_structure → coefficient_height_control → algebraic_separation_property
  N2 : entropy_admissibility → pair_sum_zero_structure → algebraic_separation_property → ring_like_structure_on_relation
  T1 : nonvanishing_conjecture → nondegenerate_implies_isolated_zero → ring_like_structure_on_relation → V_sum
  iterated_tower_bounds : perturbation_solvability → solution_norm_estimate → inner_product_approximation_bound_fock_space_operator_algebra → pair_nonvanishing_indexed_family
  approximation_hypotheses_valuation_definitions : exists_presentation_x → kahler_pair_anticommutation_holds_for_all_models → nonvanishing_conjecture → boundedness_implies_weighted_bound_for_all_models → separating_polynomial_property_bounded_degree_variety_conjectures → existence_of_operator_pair → V_sum → pair_nonvanishing_indexed_family → coefficient_height_control →
    perturbation_derivative_bound → local_invariant_is_global → existence_taylor_approx_matrix
  M0 : matrix_embedding_properties_fock_space_operator_algebra_3
  exp_half_product : gramian_properties
  M2 : matrix_embedding_properties_fock_space_operator_algebra_3 → nearby_commutator_inequality
  limit_height_properties : matrix_embedding_properties_fock_space_operator_algebra_3 → nilpotent_commutator_lower_bound
  valuation_integral_closure_convergence : matrix_embedding_properties_fock_space_operator_algebra_3 → gramian_properties → nearby_commutator_inequality → determinant_exp_inequality
  transfer_structure_and_integral_closure : analytic_log_concavity
  teichmuller_lifting_and_ramification : matrix_embedding_properties_fock_space_operator_algebra_3 → coefficient_height_control → bounded_multilinear_analytic → determinant_exp_inequality → analytic_log_concavity → representation_curvature_bound
  function_class_existence : matrix_embedding_properties_fock_space_operator_algebra_3 → coefficient_height_control → bounded_multilinear_analytic → inner_product_continuity
  galois_pullback_actions : matrix_embedding_properties_fock_space_operator_algebra_3 → coefficient_height_control → gramian_properties → nilpotent_commutator_lower_bound → representation_curvature_bound → inner_product_continuity → existence_of_compatible_bound
  S0 : subharmonic_axioms
  S1 : subharmonic_axioms → subharmonic_global_bound
  kth_power_subalgebra_galois_action : subharmonic_axioms → Liouville
  monotone_and_tensor : coefficient_height_control → subharmonic_global_bound → norm_bound_on_ball
  root_counting_bound : coefficient_height_control → perturbation_derivative_bound → subst_properties → subst_analytic_limit_properties → Liouville → norm_invariance_under_gauge
  ring_hom_row_transfer : subst_properties → norm_invariance_under_gauge → equivariance_preserving
  finite_orbit_finiteness : coefficient_height_control → perturbation_derivative_bound → subst_properties → subst_analytic_limit_properties → system_compactness_condition
  pair_data_approximation_germ_main : coefficient_height_control → perturbation_derivative_bound → Lift
  valuation_subring_integrality_5 : coefficient_height_control → perturbation_derivative_bound → subst_properties → subst_analytic_limit_properties → system_compactness_condition → Lift → height_bounds_and_homogenization → analytic_continuation_bound_fock_space_operator_algebra
  main_approximation : coefficient_height_control → subst_properties → system_compactness_condition → analytic_continuation_bound_fock_space_operator_algebra → main_multivariable_approximation

theorem parameterized_hypothesis_scheme.cons_one_prefix (R : parameterized_hypothesis_scheme) : height_bounds_and_homogenization := by
  intro n d hd
  have hO := R.coeff_map_ideal_image R.e_two_arg_function R.A2
  have hB := R.K2 R.K1
  have hK := R.base_case_prop R.K1 hB
  have hS := R.residue_ring_homomorphism R.K1
  have hL := R.A1 R.e_two_arg_function
  obtain ⟨r, θ, hθ⟩ := R.approximation_hypotheses_valuation_definitions (R.isderm_structure_2 R.ackermann_13 R.weighted_summable_submodule R.zmod_two R.uniform_scaling_bound R.surjectivity_from_section R.compactness_and_coefficient_bounds R.prime_ideal_from_open_set R.clifford_algebra_representations) hK hS
    (R.valuation_integrality_spectral R.K1 hB hK (R.holomorphic_approximation hO) (R.weight_decomposition_proximity R.K1 R.weighted_finsupp_sum_def (R.E2 R.K1) (R.lie_adjugation_intertwining R.K1))) (R.E6 R.K1 R.e_two_arg_function) (R.E7 R.K1 hK R.ideal_dimension_formula R.G2)
    (R.T1 hS R.A2 (R.N2 R.K1 R.ackermann_13 (R.height_bound_implications R.K1 R.ackermann_13 R.e_two_arg_function))) (R.iterated_tower_bounds (R.lie_adjoint_and_bilinear_forms R.poly_q) (R.matrix_bound_from_data R.poly_q) (R.least_value_vanishing R.poly_q)) R.e_two_arg_function hO
    (R.rational_or_closure_prop R.e_two_arg_function R.A2) n d hd
  obtain ⟨c, hc⟩ := R.galois_pullback_actions R.M0 R.e_two_arg_function R.exp_half_product (R.limit_height_properties R.M0) (R.teichmuller_lifting_and_ramification R.M0 R.e_two_arg_function hL (R.valuation_integral_closure_convergence R.M0 R.exp_half_product (R.M2 R.M0)) R.transfer_structure_and_integral_closure)
    (R.function_class_existence R.M0 R.e_two_arg_function hL) n d r θ hθ
  have h4 := R.monotone_and_tensor R.e_two_arg_function (R.S1 R.S0) n d r c _ hc
  exact ⟨r, c, _, hc, h4, R.ring_hom_row_transfer R.etale_subring_valuation (R.root_counting_bound R.e_two_arg_function hO R.etale_subring_valuation (R.height_bound_thue_siegel R.e_two_arg_function R.etale_subring_valuation) (R.kth_power_subalgebra_galois_action R.S0)) n d r c _ (by omega) hc h4⟩

theorem parameterized_hypothesis_scheme.derive_from_bundle_fock_space_operator_algebra_3 (R : parameterized_hypothesis_scheme) : main_multivariable_approximation :=
  have hO := R.coeff_map_ideal_image R.e_two_arg_function R.A2
  have hF := R.height_bound_thue_siegel R.e_two_arg_function R.etale_subring_valuation
  have hP := R.finite_orbit_finiteness R.e_two_arg_function hO R.etale_subring_valuation hF
  R.main_approximation R.e_two_arg_function R.etale_subring_valuation hP (R.valuation_subring_integrality_5 R.e_two_arg_function hO R.etale_subring_valuation hF hP (R.pair_data_approximation_germ_main R.e_two_arg_function hO) R.cons_one_prefix)

end derivation_frame_existence.spectral_sl2_analytic
