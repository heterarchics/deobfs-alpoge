import Proofs.gram_determinant_potential

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

def reindexed_matrix_det {R : Type} [CommRing R] {k N : ℕ} (B : Fin k → Fin N → R) (α : Fin k → Fin N) : R :=
  (Matrix.of fun a b => B a (α b)).det

def analytic_jacobian_extension {n N : ℕ} (χ : lifting_data_valuation_ring_axioms n → lifting_data_valuation_ring_axioms N) (t : lifting_data_valuation_ring_axioms n) : Fin (n + 1) → lifting_data_valuation_ring_axioms N :=
  Fin.cons (χ t) fun j => fderiv ℂ χ t (standard_basis_vector_main_multivariable_approximation j)

def weight_bound_properties : Prop := ∀ N k : ℕ,
  (∀ B : Fin k → lifting_data_valuation_ring_axioms N, (k.factorial : ℝ) * vandermonde_moment_matrix B = squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) ∧ (0 < vandermonde_moment_matrix B ↔ LinearIndependent ℂ B) ∧
    ∀ M : Matrix (Fin k) (Fin k) ℂ, vandermonde_moment_matrix (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * vandermonde_moment_matrix B) ∧
  ∀ y : lifting_data_valuation_ring_axioms N, y ≠ 0 → (∀ V : Fin k → lifting_data_valuation_ring_axioms N,
      vandermonde_moment_matrix (Fin.cons y V : Fin (k + 1) → lifting_data_valuation_ring_axioms N) ≤ squared_norm_sum_main_multivariable_approximation y ^ (k + 1) * ((∑ j, normalized_schur_complement y (V j)) / k) ^ k) ∧
    ∀ V, complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (squared_norm_sum_main_multivariable_approximation z)) y V = normalized_schur_complement y V ∧ 0 ≤ normalized_schur_complement y V ∧ normalized_schur_complement y V ≤ squared_norm_sum_main_multivariable_approximation V / squared_norm_sum_main_multivariable_approximation y ∧
      ∀ c a : ℂ, c ≠ 0 → normalized_schur_complement (c • y) (c • V + a • y) = normalized_schur_complement y V

def cone_regularization_property : Prop := ∀ (N n : ℕ) (C : Cone N n), IsCompact {y ∈ C.adjoin_element_of_sequence | squared_norm_sum_main_multivariable_approximation y = 1} ∧
  (∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ), (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.adjoin_element_of_sequence, ∀ V,
    C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
  ∀ y ∈ C.adjoin_element_of_sequence, (∀ c : ℂ, c ≠ 0 → c • y ∈ C.adjoin_element_of_sequence ∧ ∀ V, C.busemann_retraction_structure y V → C.busemann_retraction_structure (c • y) V) ∧
    (∃ V : Fin n → lifting_data_valuation_ring_axioms N, C.base_change_fiber_data y (Fin.cons y V)) ∧
    (∀ B, C.base_change_fiber_data y B → ∀ V, C.busemann_retraction_structure y V → V ∈ Submodule.span ℂ (Set.range B)) ∧
    (∀ V : Fin n → lifting_data_valuation_ring_axioms N, C.base_change_fiber_data y (Fin.cons y V) → ∃ χ : lifting_data_valuation_ring_axioms n → lifting_data_valuation_ring_axioms N, AnalyticAt ℂ χ 0 ∧
      analytic_jacobian_extension χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.base_change_fiber_data (χ t) (analytic_jacobian_extension χ t)) ∧
    ∀ (χ : lifting_data_valuation_ring_axioms n → lifting_data_valuation_ring_axioms N) (t₀ : lifting_data_valuation_ring_axioms n), AnalyticAt ℂ χ t₀ → χ t₀ = y →
      (∀ᶠ t in 𝓝 t₀, C.base_change_fiber_data (χ t) (analytic_jacobian_extension χ t)) → ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.adjoin_element_of_sequence] y, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t

def gauss_norm : Prop := ∀ (N n : ℕ) (C : Cone N n), ∃ K, C.valuation_subring_condition_Frame K

def bundled_prop_structure_with_evaluation_and_reduction : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), smooth_scale_invariant φ →
  (∃ H : lifting_data_valuation_ring_axioms N → Fin N → Fin N → ℂ, ContinuousOn H C.adjoin_element_of_sequence ∧ ∀ y ∈ C.adjoin_element_of_sequence, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.submodule_2 δ φ y V = quadratic_poly_def (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.adjoin_element_of_sequence, |φ y| ≤ b ∧ ∀ V, |C.submodule_2 δ φ y V| ≤ b * normalized_schur_complement y V ∧ |complex_hessian_quadratic_form_main_multivariable_approximation φ y V| ≤ b * normalized_schur_complement y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.submodule_2 δ φ (c • y) (c • V + a • y) = C.submodule_2 δ φ y V) ∧
  (∀ (X : ℂ → lifting_data_valuation_ring_axioms N) (B : ℂ → Fin (n + 1) → lifting_data_valuation_ring_axioms N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.base_change_fiber_data (X t) (B t)) → ContDiffAt ℝ 2 (fun t => weighted_log_potential δ φ (X t) (B t)) z ∧
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => weighted_log_potential δ φ (X t) (B t)) z 1 = C.submodule_2 δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → lifting_data_valuation_ring_axioms N) (B : ℂ → Fin (n + 1) → lifting_data_valuation_ring_axioms N), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ B (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.base_change_fiber_data (X z) (B z)) →
      C.weighted_log_integral δ φ X = Real.circleAverage (fun z => weighted_log_potential δ φ (X z) (B z)) 0 1 - weighted_log_potential δ φ (X 0) (B 0)

def derivative_norm_integral_bound : Prop := ∀ (N : ℕ) (L : ℝ), ∃ b, ∀ (X : ℂ → lifting_data_valuation_ring_axioms N) (a : ℂ) (s : ℝ), 0 < s →
  DifferentiableOn ℂ X (ball a s) → (∀ z ∈ ball a s, X z ≠ 0) →
  IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball a s) → ∫ z in ball a s, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) ≤ L →
    s ^ 2 * (squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a)) ≤ b * ∫ z in ball a s, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)

def scaling_log_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), smooth_scale_invariant φ → ∃ b, ∀ x X,
  C.pos_def_separated_adjoint_bounded x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.pos_def_separated_adjoint_bounded x (fun z => X (r * z)) ∧
    winding_number_integral (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) ∧
    |C.weighted_log_integral δ φ X - C.weighted_log_integral δ φ fun z => X (r * z)| ≤ b * winding_number_integral X * (-Real.log r)

def analytic_vector_inverse : Prop := ∀ (ι : Type) [Fintype ι] (f : ℂ → ι → ℂ), finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation f → (∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) →
  ∃ g : ℂ → ι → ℂ, finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z ⬝ᵥ f z = 1

def analytic_projection_factorization : Prop := ∀ (N : ℕ) (P : ℂ → Fin N → Fin N → ℂ), finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation P →
  (∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) * Matrix.of (P z) = Matrix.of (P z)) →
  ∃ U W : ℂ → Fin N → Fin N → ℂ, finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U ∧ finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation W ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    Matrix.of (W z) * Matrix.of (U z) = 1 ∧ Matrix.of (P z) * Matrix.of (U z) = Matrix.of (U z) * Matrix.of (P 0)

def cone_analytic_trivialization : Prop := ∀ (N n : ℕ) (C : Cone N n) (X : ℂ → lifting_data_valuation_ring_axioms N), finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.adjoin_element_of_sequence) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ B L, C.bounded_orthonormal_frame T (fun z => X (r * z)) B L

def cone_approximation_existence : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ) (x : lifting_data_valuation_ring_axioms N) (D : ℝ), smooth_scale_invariant φ →
  x ∈ C.adjoin_element_of_sequence → C.derivative_bound x D → C.submeanish_property δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.minimizer_condition δ φ ε x X ∧
    ε * (1 + winding_number_integral X) ≤ η ∧ C.weighted_log_integral δ φ X ≤ D

def analytic_extension_into_cone : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ) (x : lifting_data_valuation_ring_axioms N) (ε : ℝ) (X : ℂ → lifting_data_valuation_ring_axioms N),
  smooth_scale_invariant φ → 0 < ε → C.minimizer_condition δ φ ε x X →
    ∃ Y, finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.adjoin_element_of_sequence

def analytic_real_to_complex_decomposition : Prop := ∀ f : ℂ → ℂ, AnalyticOnNhd ℝ f (sphere 0 1) → ∃ a b : ℂ → ℂ,
  AnalyticOnNhd ℂ a (closedBall 0 1) ∧ AnalyticOnNhd ℂ b (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, f z = a z + star (b z)

def analytic_factorization_2 : Prop := ∀ (k : ℕ) (H : ℂ → Fin k → Fin k → ℂ), AnalyticOnNhd ℝ H (sphere 0 1) →
  (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (H z)).PosDef) → ∃ U : ℂ → Fin k → Fin k → ℂ,
    AnalyticOnNhd ℂ U (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (H z)

def logHeight_reduction : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ T', ∀ X B L, C.bounded_orthonormal_frame T X B L → ∃ (η : ℂ → ℂ) (L' : _),
  AnalyticOnNhd ℂ η (closedBall 0 1) ∧ C.bounded_orthonormal_frame T' (fun z => exp (η z) • X z) B L' ∧
    (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (exp (η z) • X z) = 1) ∧ winding_number_integral (fun z => exp (η z) • X z) ≤ winding_number_integral X

def construction_data_structure_matrix_quadratic_forms : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), C.global_good_frame_hypothesis δ φ →
  ∃ (R e : ℕ) (σ : Fin R → _) (c : Fin R → Fin R → _), C.sos_certificate_condition δ φ e σ c

def cone_positive_definite_log_bound : Prop := ∀ (N R : ℕ) (c : lifting_data_valuation_ring_axioms N → Fin R → Fin R → ℂ) (S : Set (lifting_data_valuation_ring_axioms N)), ContDiffOn ℝ ∞ c {0}ᶜ →
  (∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) → IsCompact S → 0 ∉ S → (∀ y ∈ S, (Matrix.of (c y)).PosDef) →
  ∃ b ≥ 0, ∀ (X : ℂ → lifting_data_valuation_ring_axioms N) (η : ℂ → lifting_data_valuation_ring_axioms R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
    (∃ a : ℂ, a • X z ∈ S) →
      -b * normalized_schur_complement (X z) (deriv X z) ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (quadratic_poly_def (Matrix.of (c (X t))) (η t))) z 1

def cone_extension_bound_main_multivariable_approximation : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), C.global_good_frame_hypothesis δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X B L, C.bounded_orthonormal_frame T X B L → (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1) → ∃ b : ℂ → Fin n → lifting_data_valuation_ring_axioms N, analytic_bounded_on_unit_ball T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.base_change_fiber_data (X z) (Fin.cons (X z) (b z))) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.submodule_2 δ φ (X z) (b z j) ≤ n ∧ ∑ j, normalized_schur_complement (X z) (b z j) ≤ A ∧
      Real.exp (-φ (X z)) ≤ vandermonde_moment_matrix (Fin.cons (X z) (b z) : Fin (n + 1) → lifting_data_valuation_ring_axioms N)) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X t) (t • b t j)) z 1 ≤ A * (1 + winding_number_integral X)

def reduction_problem_data : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0,
  ∃ E : lifting_data_valuation_ring_axioms N × (Fin (n + 1) → lifting_data_valuation_ring_axioms N) × lifting_data_valuation_ring_axioms (n + 1) → lifting_data_valuation_ring_axioms N, ∀ y B L, C.base_change_fiber_data y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ →
    ‖B‖ ≤ T → ‖L‖ ≤ T → (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → E (y, L, 0) = y ∧
      ∀ v ∈ closedBall (0 : lifting_data_valuation_ring_axioms (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.adjoin_element_of_sequence ∧
        ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a

def fiberwise_deformation : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X B L V, C.bounded_orthonormal_frame T X B L →
  analytic_bounded_on_unit_ball T V → V 0 = 0 → (∀ z ∈ closedBall (0 : ℂ) 1, C.busemann_retraction_structure (X z) (V z)) → ∃ Y, C.second_order_expansion ρ T' X V Y

def circle_average_bound_cone_bound_implication_chain : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ) (ρ T : ℝ), smooth_scale_invariant φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X B L V Y, C.bounded_orthonormal_frame T X B L → analytic_bounded_on_unit_ball T V → C.second_order_expansion ρ T X V Y →
    CircleIntegrable (fun t => C.weighted_log_integral δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.weighted_log_integral δ φ (Y t)) 0 s ≤
      C.weighted_log_integral δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.submodule_2 δ φ (X z) (V z)) 0 1 + η)

def cone_integral_curvature {N : ℕ} (X V : ℂ → lifting_data_valuation_ring_axioms N) (a : ℂ → ℂ) : ℝ := ∫ z in ball (0 : ℂ) 1,
  (squared_norm_sum_main_multivariable_approximation (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / squared_norm_sum_main_multivariable_approximation (X z)) • deriv X z) -
    normalized_schur_complement (X z) (V z) * squared_norm_sum_main_multivariable_approximation (deriv X z)) / squared_norm_sum_main_multivariable_approximation (X z)

def cone_exponential_average_bound_main_multivariable_approximation_2 : Prop := ∀ (N n : ℕ) (C : Cone N n) (ρ T : ℝ), 0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∀ X B L V Y (a : ℂ → ℂ), C.bounded_orthonormal_frame T X B L → analytic_bounded_on_unit_ball T V → C.second_order_expansion ρ T X V Y →
    AnalyticOnNhd ℂ a (closedBall 0 1) → ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T →
    CircleIntegrable (fun t => winding_number_integral fun z => exp (-t * a z) • Y t z) 0 s ∧
    Real.circleAverage (fun t => winding_number_integral fun z => exp (-t * a z) • Y t z) 0 s ≤ winding_number_integral X + s ^ 2 * (cone_integral_curvature X V a + η)

def cone_gauge_function_bound : Prop := ∀ (N : ℕ) (T : ℝ), ∃ T', ∀ (X V : ℂ → lifting_data_valuation_ring_axioms N) (A : ℝ), analytic_bounded_on_unit_ball T X → analytic_bounded_on_unit_ball T V →
  (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) → (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1 ∧ normalized_schur_complement (X z) (V z) ≤ A) →
  ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T' ∧
    cone_integral_curvature X V a ≤ (∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X t) (V t)) z 1) + 2 * A * winding_number_integral X

def functional_lower_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), 0 ≤ δ → C.global_good_frame_hypothesis δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X B L, C.bounded_orthonormal_frame T X B L → C.pos_def_separated_adjoint_bounded x X →
    (∀ Y, C.pos_def_separated_adjoint_bounded x Y → C.modified_energy_functional δ φ ε Y ≤ C.modified_energy_functional δ φ ε X + θ) →
      -C.weighted_log_integral δ φ X - A * ε * (1 + winding_number_integral X) - η ≤ φ x

def pointwise_functional_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ) (x : lifting_data_valuation_ring_axioms N) (D : ℝ), 0 ≤ δ →
  C.global_good_frame_hypothesis δ φ → x ∈ C.adjoin_element_of_sequence → C.derivative_bound x D → C.submeanish_property δ x → -D ≤ φ x

end bounded_height_framework.main_multivariable_approximation
