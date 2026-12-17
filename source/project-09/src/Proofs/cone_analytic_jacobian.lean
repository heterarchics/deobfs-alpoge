import Proofs.gram_determinant_potential

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

def reindexed_matrix_det {R : Type} [CommRing R] {k N : ℕ} (B : Fin k → Fin N → R) (α : Fin k → Fin N) : R :=
  (Matrix.of fun a b => B a (α b)).det

def analytic_jacobian_extension {n N : ℕ} (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N) (t : complex_vector_main_multivariable_approximation n) : Fin (n + 1) → complex_vector_main_multivariable_approximation N :=
  Fin.cons (χ t) fun j => fderiv ℂ χ t (standard_basis_vector_main_multivariable_approximation j)

def weight_bound_properties : Prop := ∀ N k : ℕ,
  (∀ B : Fin k → complex_vector_main_multivariable_approximation N, (k.factorial : ℝ) * inner_product_of_up_maps_formula B = squared_norm_sum_main_multivariable_approximation (reindexed_matrix_det B) ∧ (0 < inner_product_of_up_maps_formula B ↔ LinearIndependent ℂ B) ∧
    ∀ M : Matrix (Fin k) (Fin k) ℂ, inner_product_of_up_maps_formula (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * inner_product_of_up_maps_formula B) ∧
  ∀ y : complex_vector_main_multivariable_approximation N, y ≠ 0 → (∀ V : Fin k → complex_vector_main_multivariable_approximation N,
      inner_product_of_up_maps_formula (Fin.cons y V : Fin (k + 1) → complex_vector_main_multivariable_approximation N) ≤ squared_norm_sum_main_multivariable_approximation y ^ (k + 1) * ((∑ j, normalized_schur_complement y (V j)) / k) ^ k) ∧
    ∀ V, complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (squared_norm_sum_main_multivariable_approximation z)) y V = normalized_schur_complement y V ∧ 0 ≤ normalized_schur_complement y V ∧ normalized_schur_complement y V ≤ squared_norm_sum_main_multivariable_approximation V / squared_norm_sum_main_multivariable_approximation y ∧
      ∀ c a : ℂ, c ≠ 0 → normalized_schur_complement (c • y) (c • V + a • y) = normalized_schur_complement y V

def cone_regularization_property : Prop := ∀ (N n : ℕ) (C : Cone N n), IsCompact {y ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation y = 1} ∧
  (∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ), (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.cone_set, ∀ V,
    C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
  ∀ y ∈ C.cone_set, (∀ c : ℂ, c ≠ 0 → c • y ∈ C.cone_set ∧ ∀ V, C.busemann_retraction_structure y V → C.busemann_retraction_structure (c • y) V) ∧
    (∃ V : Fin n → complex_vector_main_multivariable_approximation N, C.matrix_submodule_retraction y (Fin.cons y V)) ∧
    (∀ B, C.matrix_submodule_retraction y B → ∀ V, C.busemann_retraction_structure y V → V ∈ Submodule.span ℂ (Set.range B)) ∧
    (∀ V : Fin n → complex_vector_main_multivariable_approximation N, C.matrix_submodule_retraction y (Fin.cons y V) → ∃ χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N, AnalyticAt ℂ χ 0 ∧
      analytic_jacobian_extension χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t)) ∧
    ∀ (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N) (t₀ : complex_vector_main_multivariable_approximation n), AnalyticAt ℂ χ t₀ → χ t₀ = y →
      (∀ᶠ t in 𝓝 t₀, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t)) → ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.cone_set] y, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t

def gauss_norm : Prop := ∀ (N n : ℕ) (C : Cone N n), ∃ K, C.valuation_kernel_log_identity K

def hermitian_majorant_and_circle_average : Prop := ∀ (N n : ℕ) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), smooth_scale_invariant φ →
  (∃ H : complex_vector_main_multivariable_approximation N → Fin N → Fin N → ℂ, ContinuousOn H C.cone_set ∧ ∀ y ∈ C.cone_set, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.submodule_x δ φ y V = product_upper_set (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.cone_set, |φ y| ≤ b ∧ ∀ V, |C.submodule_x δ φ y V| ≤ b * normalized_schur_complement y V ∧ |complex_hessian_quadratic_form_main_multivariable_approximation φ y V| ≤ b * normalized_schur_complement y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.submodule_x δ φ (c • y) (c • V + a • y) = C.submodule_x δ φ y V) ∧
  (∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (B : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.matrix_submodule_retraction (X t) (B t)) → ContDiffAt ℝ 2 (fun t => weighted_log_potential δ φ (X t) (B t)) z ∧
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => weighted_log_potential δ φ (X t) (B t)) z 1 = C.submodule_x δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (B : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ B (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.matrix_submodule_retraction (X z) (B z)) →
      C.weighted_log_integral δ φ X = Real.circleAverage (fun z => weighted_log_potential δ φ (X z) (B z)) 0 1 - weighted_log_potential δ φ (X 0) (B 0)

def derivative_norm_integral_bound : Prop := ∀ (N : ℕ) (L : ℝ), ∃ b, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (a : ℂ) (s : ℝ), 0 < s →
  DifferentiableOn ℂ X (ball a s) → (∀ z ∈ ball a s, X z ≠ 0) →
  IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball a s) → ∫ z in ball a s, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) ≤ L →
    s ^ 2 * (squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a)) ≤ b * ∫ z in ball a s, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)

def scaling_log_bound : Prop := ∀ (N n : ℕ) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), smooth_scale_invariant φ → ∃ b, ∀ x X,
  C.valid_configuration x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.valid_configuration x (fun z => X (r * z)) ∧
    winding_number_integral (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) ∧
    |C.weighted_log_integral δ φ X - C.weighted_log_integral δ φ fun z => X (r * z)| ≤ b * winding_number_integral X * (-Real.log r)

def analytic_vector_inverse : Prop := ∀ (ι : Type) [Fintype ι] (f : ℂ → ι → ℂ), continuous_differentiable_integrable_on_unit_ball f → (∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) →
  ∃ g : ℂ → ι → ℂ, continuous_differentiable_integrable_on_unit_ball g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z ⬝ᵥ f z = 1

def analytic_projection_factorization : Prop := ∀ (N : ℕ) (P : ℂ → Fin N → Fin N → ℂ), continuous_differentiable_integrable_on_unit_ball P →
  (∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) * Matrix.of (P z) = Matrix.of (P z)) →
  ∃ U W : ℂ → Fin N → Fin N → ℂ, continuous_differentiable_integrable_on_unit_ball U ∧ continuous_differentiable_integrable_on_unit_ball W ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    Matrix.of (W z) * Matrix.of (U z) = 1 ∧ Matrix.of (P z) * Matrix.of (U z) = Matrix.of (U z) * Matrix.of (P 0)

def cone_analytic_trivialization : Prop := ∀ (N n : ℕ) (C : Cone N n) (X : ℂ → complex_vector_main_multivariable_approximation N), continuous_differentiable_integrable_on_unit_ball X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ B L, C.bounded_orthonormal_frame T (fun z => X (r * z)) B L

def cone_approximation_existence : Prop := ∀ (N n : ℕ) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (x : complex_vector_main_multivariable_approximation N) (D : ℝ), smooth_scale_invariant φ →
  x ∈ C.cone_set → C.derivative_bound x D → C.circle_average_bound δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.minimizer_condition δ φ ε x X ∧
    ε * (1 + winding_number_integral X) ≤ η ∧ C.weighted_log_integral δ φ X ≤ D

def trivial_pair_and_integrality : Prop := ∀ (N n : ℕ) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (x : complex_vector_main_multivariable_approximation N) (ε : ℝ) (X : ℂ → complex_vector_main_multivariable_approximation N),
  smooth_scale_invariant φ → 0 < ε → C.minimizer_condition δ φ ε x X →
    ∃ Y, continuous_differentiable_integrable_on_unit_ball Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.cone_set

def analytic_real_to_complex_decomposition : Prop := ∀ f : ℂ → ℂ, AnalyticOnNhd ℝ f (sphere 0 1) → ∃ a b : ℂ → ℂ,
  AnalyticOnNhd ℂ a (closedBall 0 1) ∧ AnalyticOnNhd ℂ b (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, f z = a z + star (b z)

def analytic_factorization_2 : Prop := ∀ (k : ℕ) (H : ℂ → Fin k → Fin k → ℂ), AnalyticOnNhd ℝ H (sphere 0 1) →
  (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (H z)).PosDef) → ∃ U : ℂ → Fin k → Fin k → ℂ,
    AnalyticOnNhd ℂ U (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (H z)

def cone_analytic_normalization : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ T', ∀ X B L, C.bounded_orthonormal_frame T X B L → ∃ (η : ℂ → ℂ) (L' : _),
  AnalyticOnNhd ℂ η (closedBall 0 1) ∧ C.bounded_orthonormal_frame T' (fun z => exp (η z) • X z) B L' ∧
    (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (exp (η z) • X z) = 1) ∧ winding_number_integral (fun z => exp (η z) • X z) ≤ winding_number_integral X

def certificate_type : Prop := ∀ (N n : ℕ) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), C.global_good_frame_hypothesis δ φ →
  ∃ (R e : ℕ) (σ : Fin R → _) (c : Fin R → Fin R → _), C.sos_certificate_condition δ φ e σ c

def cone_positive_definite_log_bound : Prop := ∀ (N R : ℕ) (c : complex_vector_main_multivariable_approximation N → Fin R → Fin R → ℂ) (S : Set (complex_vector_main_multivariable_approximation N)), ContDiffOn ℝ ∞ c {0}ᶜ →
  (∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) → IsCompact S → 0 ∉ S → (∀ y ∈ S, (Matrix.of (c y)).PosDef) →
  ∃ b ≥ 0, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (η : ℂ → complex_vector_main_multivariable_approximation R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
    (∃ a : ℂ, a • X z ∈ S) →
      -b * normalized_schur_complement (X z) (deriv X z) ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (product_upper_set (Matrix.of (c (X t))) (η t))) z 1

def cone_extension_bound_main_multivariable_approximation : Prop := ∀ (N n : ℕ) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), C.global_good_frame_hypothesis δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X B L, C.bounded_orthonormal_frame T X B L → (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1) → ∃ b : ℂ → Fin n → complex_vector_main_multivariable_approximation N, analytic_bounded_on_unit_ball T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.matrix_submodule_retraction (X z) (Fin.cons (X z) (b z))) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.submodule_x δ φ (X z) (b z j) ≤ n ∧ ∑ j, normalized_schur_complement (X z) (b z j) ≤ A ∧
      Real.exp (-φ (X z)) ≤ inner_product_of_up_maps_formula (Fin.cons (X z) (b z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X t) (t • b t j)) z 1 ≤ A * (1 + winding_number_integral X)

def filtration_data_structure_submodule_filtration_floor_decomposition : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0,
  ∃ E : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation N, ∀ y B L, C.matrix_submodule_retraction y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ →
    ‖B‖ ≤ T → ‖L‖ ≤ T → (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → E (y, L, 0) = y ∧
      ∀ v ∈ closedBall (0 : complex_vector_main_multivariable_approximation (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.cone_set ∧
        ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a

def cone_approximation_exists : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X B L V, C.bounded_orthonormal_frame T X B L →
  analytic_bounded_on_unit_ball T V → V 0 = 0 → (∀ z ∈ closedBall (0 : ℂ) 1, C.busemann_retraction_structure (X z) (V z)) → ∃ Y, C.second_order_expansion ρ T' X V Y

def cone_circle_average_bound_main_multivariable_approximation : Prop := ∀ (N n : ℕ) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (ρ T : ℝ), smooth_scale_invariant φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X B L V Y, C.bounded_orthonormal_frame T X B L → analytic_bounded_on_unit_ball T V → C.second_order_expansion ρ T X V Y →
    CircleIntegrable (fun t => C.weighted_log_integral δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.weighted_log_integral δ φ (Y t)) 0 s ≤
      C.weighted_log_integral δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.submodule_x δ φ (X z) (V z)) 0 1 + η)

def cone_integral_curvature {N : ℕ} (X V : ℂ → complex_vector_main_multivariable_approximation N) (a : ℂ → ℂ) : ℝ := ∫ z in ball (0 : ℂ) 1,
  (squared_norm_sum_main_multivariable_approximation (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / squared_norm_sum_main_multivariable_approximation (X z)) • deriv X z) -
    normalized_schur_complement (X z) (V z) * squared_norm_sum_main_multivariable_approximation (deriv X z)) / squared_norm_sum_main_multivariable_approximation (X z)

def cone_exponential_average_bound_main_multivariable_approximation_2 : Prop := ∀ (N n : ℕ) (C : Cone N n) (ρ T : ℝ), 0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∀ X B L V Y (a : ℂ → ℂ), C.bounded_orthonormal_frame T X B L → analytic_bounded_on_unit_ball T V → C.second_order_expansion ρ T X V Y →
    AnalyticOnNhd ℂ a (closedBall 0 1) → ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T →
    CircleIntegrable (fun t => winding_number_integral fun z => exp (-t * a z) • Y t z) 0 s ∧
    Real.circleAverage (fun t => winding_number_integral fun z => exp (-t * a z) • Y t z) 0 s ≤ winding_number_integral X + s ^ 2 * (cone_integral_curvature X V a + η)

def cone_gauge_function_bound : Prop := ∀ (N : ℕ) (T : ℝ), ∃ T', ∀ (X V : ℂ → complex_vector_main_multivariable_approximation N) (A : ℝ), analytic_bounded_on_unit_ball T X → analytic_bounded_on_unit_ball T V →
  (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) → (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1 ∧ normalized_schur_complement (X z) (V z) ≤ A) →
  ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T' ∧
    cone_integral_curvature X V a ≤ (∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X t) (V t)) z 1) + 2 * A * winding_number_integral X

def cone_potential_lower_bound : Prop := ∀ (N n : ℕ) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), 0 ≤ δ → C.global_good_frame_hypothesis δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X B L, C.bounded_orthonormal_frame T X B L → C.valid_configuration x X →
    (∀ Y, C.valid_configuration x Y → C.defect_term δ φ ε Y ≤ C.defect_term δ φ ε X + θ) →
      -C.weighted_log_integral δ φ X - A * ε * (1 + winding_number_integral X) - η ≤ φ x

def cone_dual_bound_main_multivariable_approximation_2 : Prop := ∀ (N n : ℕ) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (x : complex_vector_main_multivariable_approximation N) (D : ℝ), 0 ≤ δ →
  C.global_good_frame_hypothesis δ φ → x ∈ C.cone_set → C.derivative_bound x D → C.circle_average_bound δ x → -D ≤ φ x

end bounded_height_framework.main_multivariable_approximation
