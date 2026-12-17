import Proofs.implicit_function_branch_weight
import Proofs.cone_analytic_jacobian

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff

namespace bounded_height_framework.transcendence_height_bounds_2
open main_multivariable_approximation

variable {n : ℕ}

def def_local_max_sublevel_set (c : ℝ) (w : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : Prop :=
  ∀ ψ : complex_vector_main_multivariable_approximation n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → matrix_determinant_bound_main_multivariable_approximation c ψ y

def def_jacobian_determinant_norm_sq (f : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (y : complex_vector_main_multivariable_approximation n) : ℝ := ‖(Matrix.of fun j => fderiv ℂ f y (pigeonhole_large_coordinate j)).det‖ ^ 2

def def_legendre_transform (ρ : complex_vector_main_multivariable_approximation n → ℝ) (τ : ℝ) (a w : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : ℝ :=
  sInf ((fun σ => mollified_function_value ρ (Real.exp σ) w y - τ * σ - τ * Real.log (a y - σ)) '' Iio (a y))

def valuation_log_sup (ε x : ℝ) : ℝ := if x ≤ 1 then Real.log (max x ε) + 1 - x else 0

def def_admissible_weight (Z : implicit_function_data_main_multivariable_approximation n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) : Prop := ∀ U t, Z.local_section U t →
  ContDiffOn ℝ ∞ (fun ξ => W (ξ, t ξ)) U ∧ ∀ y ∈ U, ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun ξ => W (ξ, t ξ)) y v

def def_covering_with_mass_bound (Z : implicit_function_data_main_multivariable_approximation n) (μ : ℝ) (Q : Set (complex_vector_main_multivariable_approximation n) → Set (complex_vector_main_multivariable_approximation n) → (complex_vector_main_multivariable_approximation n → ℂ) → ℝ → Prop) : Prop :=
  ∃ (k : ℕ) (U K : Fin k → Set (complex_vector_main_multivariable_approximation n)) (t : Fin k → complex_vector_main_multivariable_approximation n → ℂ) (c : Fin k → ℝ),
    (∀ i, Z.local_section (U i) (t i) ∧ IsCompact (K i) ∧ K i ⊆ U i ∧ 0 < c i ∧ Q (U i) (K i) (t i) (c i)) ∧
    (Pairwise fun i j => ∀ ξ ∈ K i ∩ K j, t i ξ ≠ t j ξ) ∧ μ ≤ ∑ i, c i * (volume (K i)).toReal

def def_weighted_capacity_lower_bound (Z : implicit_function_data_main_multivariable_approximation n) (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (μ : ℝ) : Prop :=
  def_covering_with_mass_bound Z μ fun U _ t c => fully_nonlinear_subsolution U c fun ξ => w (ξ, t ξ)

def def_local_max_covering_bound (Z : implicit_function_data_main_multivariable_approximation n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (μ : ℝ) : Prop :=
  def_covering_with_mass_bound Z μ fun _ K t c => ∀ y ∈ K, matrix_determinant_bound_main_multivariable_approximation c (fun ξ => W (ξ, t ξ)) y

def frobenius_splitting_condition (Z : implicit_function_data_main_multivariable_approximation n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (μ : ℝ) : Prop :=
  def_covering_with_mass_bound Z μ fun U _ t c => ∃ P : Matrix (Fin n) (Fin n) ℂ, c ≤ ‖P.det‖ ^ 2 ∧
    ∀ y ∈ U, ∀ v, squared_norm_sum_main_multivariable_approximation (P *ᵥ v) ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun ξ => W (ξ, t ξ)) y v

def homogeneous_form_evaluation (Z : implicit_function_data_main_multivariable_approximation n) (a : ℕ) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) {k : ℕ} (h : Fin k → complex_vector_main_multivariable_approximation n × ℂ → ℂ) : Prop :=
  (∀ i, Z.compatible_with_branches (h i) ∧ Z.uniform_bounded_integral_estimate a (fun p => W p + Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) (h i)) ∧
    ∀ c : Fin k → ℂ, (∀ p ∈ Z.cone_set, ∑ i, c i * h i p = 0) → c = 0

def def_real_determinant_identity : Prop := ∀ (n : ℕ) (L : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation n),
  (L.restrictScalars ℝ).det = ‖(Matrix.of fun j => L (pigeonhole_large_coordinate j)).det‖ ^ 2

def def_zero_set_measure_and_ball_volume : Prop := ∀ n : ℕ, (∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → volume {y | MvPolynomial.eval y f = 0} = 0) ∧
  ∀ (y : complex_vector_main_multivariable_approximation n) (r : ℝ), 0 < r → volume (ball y r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n)

def def_analytic_continuation_on_preconnected : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (U V S : Set (complex_vector_main_multivariable_approximation n)) (t u : complex_vector_main_multivariable_approximation n → ℂ), Z.local_section U t →
  Z.local_section V u → IsPreconnected S → S ⊆ U ∩ V → ∀ y ∈ S, t y = u y → EqOn t u S

def def_smooth_legendre_transform : Prop := ∀ (n : ℕ) (Ω : Set (complex_vector_main_multivariable_approximation n)) (w ρ : complex_vector_main_multivariable_approximation n → ℝ), IsOpen Ω → usc_locally_bounded_below Ω w → radial_mollifier ρ →
  ∀ (y : complex_vector_main_multivariable_approximation n) (s : ℝ), 0 < s → closedBall y s ⊆ Ω →
    ContDiffAt ℝ ∞ (fun p : complex_vector_main_multivariable_approximation n × ℝ => mollified_function_value ρ p.2 w p.1) (y, s)

def nonneg_laplacian_of_weighted_potential : Prop := ∀ (n : ℕ) (Ω : Set (complex_vector_main_multivariable_approximation n)) (w ρ : complex_vector_main_multivariable_approximation n → ℝ), IsOpen Ω → subharmonic_on_domain Ω w → radial_mollifier ρ →
  ∀ (y : complex_vector_main_multivariable_approximation n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω → ∀ v,
    0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun p : complex_vector_main_multivariable_approximation n × ℂ => mollified_function_value ρ ‖p.2‖ w p.1) (y, s) v

def laplacian_lower_bound_by_det : Prop := ∀ (n : ℕ) (Ω : Set (complex_vector_main_multivariable_approximation n)) (w ρ : complex_vector_main_multivariable_approximation n → ℝ) (c : ℝ), IsOpen Ω → subharmonic_on_domain Ω w → radial_mollifier ρ →
  fully_nonlinear_subsolution Ω c w → ∀ (y : complex_vector_main_multivariable_approximation n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω →
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ), 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) / 2 ≤ ∑ j, complex_hessian_quadratic_form_main_multivariable_approximation (fun p : complex_vector_main_multivariable_approximation n × ℂ => mollified_function_value ρ ‖p.2‖ w p.1) (y, s) (M j, μ j)

def infimum_smoothness_and_laplacian_factorization : Prop := ∀ (n : ℕ) (U : Set (complex_vector_main_multivariable_approximation n)) (a : complex_vector_main_multivariable_approximation n → ℝ) (G : complex_vector_main_multivariable_approximation n × ℝ → ℝ), IsOpen U →
  ContinuousOn a U → (∀ y ∈ U, (∀ σ < a y, ContDiffAt ℝ ∞ G (y, σ) ∧ 0 < deriv (deriv fun x => G (y, x)) σ) ∧
    ∃ σ < a y, IsMinOn (fun x => G (y, x)) (Iio (a y)) σ) →
  ContDiffOn ℝ ∞ (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) U ∧ ∀ y ∈ U, ∃ σ < a y, ∀ v, ∃ μ : ℂ,
    complex_hessian_quadratic_form_main_multivariable_approximation (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) y v =
      complex_hessian_quadratic_form_main_multivariable_approximation (fun p : complex_vector_main_multivariable_approximation n × ℂ => G (p.1, p.2.re)) (y, σ) (v, μ)

def smooth_regularization_with_laplacian_bound : Prop := ∀ (n : ℕ) (Ω U : Set (complex_vector_main_multivariable_approximation n)) (w ρ a : complex_vector_main_multivariable_approximation n → ℝ) (τ : ℝ), IsOpen Ω → IsOpen U →
  subharmonic_on_domain Ω w → radial_mollifier ρ → 0 < τ → ContDiffOn ℝ ∞ a U →
  (∀ y ∈ U, closedBall y (Real.exp (a y)) ⊆ Ω ∧ ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation a y v ≤ 0) →
  ContDiffOn ℝ ∞ (def_legendre_transform ρ τ a w) U ∧ ∀ y ∈ U, (∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (def_legendre_transform ρ τ a w) y v) ∧
    (∀ b, (∀ z ∈ closedBall y (Real.exp (a y)), w z ≤ b) → def_legendre_transform ρ τ a w y ≤ b - τ * (a y - 1)) ∧
    ∀ c, fully_nonlinear_subsolution Ω c w → matrix_determinant_bound_main_multivariable_approximation (c / 2 ^ n) (def_legendre_transform ρ τ a w) y

def weight_improvement_with_log_decay : Prop := ∀ (n N e b : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (a A μ τ : ℝ), 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e) → Z.admissible_weight_bounded_integrable w →
  (∀ p ∈ Z.cone_set, w p ≤ A + a * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) - b * Real.log (squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p))) → def_weighted_capacity_lower_bound Z w μ →
  ∃ (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (A' : ℝ), def_admissible_weight Z W ∧ def_local_max_covering_bound Z W (μ / 2 ^ n) ∧
    ∀ p ∈ Z.cone_set, W p ≤ A' + (a + τ) * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) - b * Real.log (squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p))

def local_matrix_factorization_of_laplacian : Prop := ∀ (n : ℕ) (f : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) (c : ℝ), 0 < n → 0 < c → ContDiffAt ℝ 2 f y →
  matrix_determinant_bound_main_multivariable_approximation c f y → ∃ P : Matrix (Fin n) (Fin n) ℂ, c / 2 ≤ ‖P.det‖ ^ 2 ∧ ∀ᶠ z in 𝓝 y, ∀ v, squared_norm_sum_main_multivariable_approximation (P *ᵥ v) ≤ complex_hessian_quadratic_form_main_multivariable_approximation f z v

def submodule_filtration_floor_decomposition : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (μ : ℝ), 0 < n → def_admissible_weight Z W → def_local_max_covering_bound Z W μ →
  frobenius_splitting_condition Z W (μ / 4)

def separated_points_volume_bound : Prop := ∀ (n : ℕ) (K : Set (complex_vector_main_multivariable_approximation n)) (P : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ), IsCompact K → 0 < δ →
  ∃ (k : ℕ) (y : Fin k → complex_vector_main_multivariable_approximation n), (∀ i, y i ∈ K) ∧ (Pairwise fun i j => δ ≤ ‖P *ᵥ (y i - y j)‖) ∧
    ‖P.det‖ ^ 2 * (volume K).toReal ≤ k * (Real.pi * δ ^ 2) ^ n

def subharmonic_addition_with_quadratic_barrier : Prop := ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), Continuous (valuation_log_sup ε) ∧ (∀ x ≥ 0, valuation_log_sup ε x ≤ 0) ∧
  ∀ (n : ℕ) (U : Set (complex_vector_main_multivariable_approximation n)) (W : complex_vector_main_multivariable_approximation n → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (y : complex_vector_main_multivariable_approximation n) (N : ℝ), IsOpen U →
    0 ≤ N → ContDiffOn ℝ ∞ W U → (∀ ξ ∈ U, ∀ v, N * squared_norm_sum_main_multivariable_approximation (P *ᵥ v) ≤ complex_hessian_quadratic_form_main_multivariable_approximation W ξ v) →
      viscosity_subsolution U fun ξ => W ξ + N * valuation_log_sup ε (squared_norm_sum_main_multivariable_approximation (P *ᵥ (ξ - y)))

def local_chart_data_transcendence_height_bounds_3 (Z : implicit_function_data_main_multivariable_approximation n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) {k : ℕ} (U : Fin k → Set (complex_vector_main_multivariable_approximation n)) (t : Fin k → complex_vector_main_multivariable_approximation n → ℂ)
    (y : Fin k → complex_vector_main_multivariable_approximation n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i, Z.local_section (U i) (t i) ∧ (P i).det ≠ 0 ∧ {ξ | squared_norm_sum_main_multivariable_approximation (P i *ᵥ (ξ - y i)) ≤ 1} ⊆ U i ∧
    ∀ ξ ∈ U i, ∀ v, (n + 1) * squared_norm_sum_main_multivariable_approximation (P i *ᵥ v) ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun ζ => W (ζ, t i ζ)) ξ v) ∧
  Pairwise fun i j => ∀ ξ ∈ U i ∩ U j, t i ξ ≠ t j ξ

def global_weight_from_local_charts : Prop := ∀ (n k : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (U : Fin k → Set (complex_vector_main_multivariable_approximation n))
  (t : Fin k → complex_vector_main_multivariable_approximation n → ℂ) (y : Fin k → complex_vector_main_multivariable_approximation n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ), def_admissible_weight Z W →
  local_chart_data_transcendence_height_bounds_3 Z W U t y P → ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), ∃ w, Z.admissible_weight_bounded_integrable w ∧ (∀ p, w p ≤ W p) ∧
    ∀ i, ∀ ξ ∈ U i, w (ξ, t i ξ) = W (ξ, t i ξ) + (n + 1) * valuation_log_sup ε (squared_norm_sum_main_multivariable_approximation (P i *ᵥ (ξ - y i)))

def local_approximation_error_bound : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n), ∃ a : ℕ, ∀ (U : Set (complex_vector_main_multivariable_approximation n)) (t : complex_vector_main_multivariable_approximation n → ℂ) (y₀ : complex_vector_main_multivariable_approximation n)
  (r : ℝ), Z.local_section U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (g : complex_vector_main_multivariable_approximation n → ℂ),
    Z.admissible_weight_bounded_integrable w → compact_support_test_function (ball y₀ r) g → ∃ h, Z.compatible_with_branches h ∧
      Z.uniform_bounded_integral_estimate a (fun p => w p + Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) h ∧ ∀ V u, Z.local_section V u →
        top_val V (fun ξ => Z.distance_p1X_2L a ξ * ‖{ζ | u ζ = t ζ}.indicator g ξ - h (ξ, u ξ)‖ ^ 2)
            (fun ξ => w (ξ, u ξ) + Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)) ≤
          C * top_val (ball y₀ r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (pigeonhole_large_coordinate j))
            (fun ξ => w (ξ, t ξ) + Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ))

def resultant_degree_bounds_3 : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n), ∃ a : ℕ, ∀ (k : ℕ) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ)
  (U : Fin k → Set (complex_vector_main_multivariable_approximation n)) (t : Fin k → complex_vector_main_multivariable_approximation n → ℂ) (y : Fin k → complex_vector_main_multivariable_approximation n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
    def_admissible_weight Z W → local_chart_data_transcendence_height_bounds_3 Z W U t y P → ∃ h : Fin k → complex_vector_main_multivariable_approximation n × ℂ → ℂ, homogeneous_form_evaluation Z a W h

def efficient_chart_covering : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (μ : ℝ), def_admissible_weight Z W → frobenius_splitting_condition Z W μ →
  ∀ᶠ m : ℕ in atTop, def_admissible_weight Z (fun p => m * W p) ∧ ∃ (k : ℕ) (U : Fin k → Set (complex_vector_main_multivariable_approximation n))
    (t : Fin k → complex_vector_main_multivariable_approximation n → ℂ) (y : Fin k → complex_vector_main_multivariable_approximation n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
      local_chart_data_transcendence_height_bounds_3 Z (fun p => m * W p) U t y P ∧ μ * m ^ n ≤ k * (30 * (n + 1)) ^ n

def linear_independent_polynomials_with_degree_bound : Prop := ∀ (n N e b : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (a A μ τ : ℝ), 0 < n → 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e) → Z.admissible_weight_bounded_integrable w →
  (∀ p ∈ Z.cone_set, w p ≤ A + a * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) - b * Real.log (squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p))) → def_weighted_capacity_lower_bound Z w μ →
  ∃ E : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)),
    μ * m ^ n ≤ k * (240 * (n + 1)) ^ n ∧ LinearIndependent ℂ S ∧ ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ,
      ∀ p ∈ Z.cone_set, ‖ring_hom_from_pq (S i) p‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ (b * m) ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (⌈m * (a + τ)⌉₊ + E)

def admissibility_from_coordinate_map_bound : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (η : complex_vector_main_multivariable_approximation n × ℂ → complex_vector_main_multivariable_approximation n) (Q : Set (complex_vector_main_multivariable_approximation n))
  (κ : ℝ), 0 < κ → IsOpen Q → Q ⊆ η '' Z.cone_set → (∀ j, Z.compatible_with_branches fun p => η p j) →
  (∀ U t, Z.local_section U t → (∀ ξ ∈ U, η (ξ, t ξ) ∈ Q) → ∀ ξ ∈ U,
    def_local_max_sublevel_set (κ * def_jacobian_determinant_norm_sq (fun ζ => η (ζ, t ζ)) ξ) (fun ζ => w (ζ, t ζ)) ξ) → def_weighted_capacity_lower_bound Z w (κ * (volume Q).toReal / 4)

def prop_implication_a_transcendence_height_bounds_3 : Prop := root_continuation_monodromy → def_analytic_continuation_on_preconnected
def prop_implication_b_transcendence_height_bounds_3 : Prop := second_derivative_axioms → circle_average_identities → def_smooth_legendre_transform → nonneg_laplacian_of_weighted_potential
def prop_implication_c_transcendence_height_bounds_3 : Prop := second_derivative_axioms → equiv_two_solution_concepts → harmonic_polynomial_approx → def_smooth_legendre_transform → laplacian_lower_bound_by_det
def prop_implication_d_transcendence_height_bounds_3 : Prop := second_derivative_axioms → laplace_transform_lipschitz → def_smooth_legendre_transform → nonneg_laplacian_of_weighted_potential → laplacian_lower_bound_by_det → infimum_smoothness_and_laplacian_factorization → smooth_regularization_with_laplacian_bound
def prop_implication_e_transcendence_height_bounds_3 : Prop := second_derivative_axioms → weight_bound_properties → equiv_two_solution_concepts → laplace_transform_lipschitz → root_continuation_monodromy → def_analytic_continuation_on_preconnected → smooth_regularization_with_laplacian_bound → weight_improvement_with_log_decay
def prop_implication_f_transcendence_height_bounds_3 : Prop := second_derivative_axioms → hessian_eigenvalue_bounds → local_matrix_factorization_of_laplacian
def prop_implication_g_transcendence_height_bounds_3 : Prop := local_matrix_factorization_of_laplacian → submodule_filtration_floor_decomposition
def prop_o_transcendence_height_bounds_3 : Prop := def_real_determinant_identity → def_zero_set_measure_and_ball_volume → separated_points_volume_bound
def prop_implication_i_transcendence_height_bounds_3 : Prop := second_derivative_axioms → weight_bound_properties → subharmonic_addition_with_quadratic_barrier
def prop_implication_j_transcendence_height_bounds_3 : Prop := def_analytic_continuation_on_preconnected → subharmonic_addition_with_quadratic_barrier → global_weight_from_local_charts
def prop_implication_k_transcendence_height_bounds_3 : Prop := second_derivative_axioms → cauchy_integral_torus → equiv_two_solution_concepts → weighted_approximation → root_continuation_monodromy → local_section_weighted_sum_bound → local_approximation_error_bound
def theta_products_and_lattice_avoidance : Prop := cauchy_integral_torus → def_zero_set_measure_and_ball_volume → global_weight_from_local_charts → local_approximation_error_bound → resultant_degree_bounds_3
def interpolation_separation_implies_chart_covering : Prop := separated_points_volume_bound → efficient_chart_covering
def seven_props_implies_linear_independent_polynomials : Prop := weighted_bound_with_powers → polynomial_divisibility_property_main_multivariable_approximation → weight_improvement_with_log_decay → submodule_filtration_floor_decomposition → efficient_chart_covering → resultant_degree_bounds_3 →
  linear_independent_polynomials_with_degree_bound
def analytic_domain_continuation_determinant_implies_admissibility : Prop := cauchy_integral_torus → root_continuation_monodromy → def_real_determinant_identity → admissibility_from_coordinate_map_bound

end bounded_height_framework.transcendence_height_bounds_2
