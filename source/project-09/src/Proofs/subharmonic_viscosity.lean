import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

def squared_norm_sum_main_multivariable_approximation {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

section subalgebra_extension_existence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def complex_hessian_quadratic_form_main_multivariable_approximation (f : E → ℝ) (y v : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ f) y v v + fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)) / 4

def complex_anti_holomorphic_derivative (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v - I * fderiv ℝ g y (I • v)) / 2

def complex_holomorphic_derivative (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v + I * fderiv ℝ g y (I • v)) / 2

def usc_locally_bounded_below (Ω : Set E) (w : E → ℝ) : Prop :=
  UpperSemicontinuousOn w Ω ∧ ∀ y ∈ Ω, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ w z

def subharmonic_on_domain (Ω : Set E) (w : E → ℝ) : Prop := usc_locally_bounded_below Ω w ∧ ∀ y v : E,
  (∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) → w y ≤ Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1

def viscosity_subsolution (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation ψ y v

def admissible_exhaustion (Ω : Set E) : Prop := IsOpen Ω ∧ ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ Ω ∧
  (∀ y ∈ Ω, ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation ρ y v) ∧ ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}

end subalgebra_extension_existence

abbrev complex_vector_main_multivariable_approximation (n : ℕ) : Type := Fin n → ℂ

variable {n : ℕ}

def standard_basis_vector_main_multivariable_approximation (j : Fin n) : complex_vector_main_multivariable_approximation n := Pi.single j 1

def directional_second_deriv_sum (f : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : ℝ := ∑ j, complex_hessian_quadratic_form_main_multivariable_approximation f y (standard_basis_vector_main_multivariable_approximation j)

def matrix_determinant_bound_main_multivariable_approximation (c : ℝ) (f : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 → (n : ℝ) ≤ ∑ j, complex_hessian_quadratic_form_main_multivariable_approximation f y (M j)

def fully_nonlinear_subsolution (Ω : Set (complex_vector_main_multivariable_approximation n)) (c : ℝ) (w : complex_vector_main_multivariable_approximation n → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : complex_vector_main_multivariable_approximation n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → matrix_determinant_bound_main_multivariable_approximation c ψ y

def radial_mollifier (ρ : complex_vector_main_multivariable_approximation n → ℝ) : Prop := ContDiff ℝ ∞ ρ ∧ (∀ ζ, 0 ≤ ρ ζ) ∧ tsupport ρ ⊆ ball 0 1 ∧
  ∫ ζ, ρ ζ = 1 ∧ ∀ (c : ℂ) (ζ : complex_vector_main_multivariable_approximation n), ‖c‖ = 1 → ρ (c • ζ) = ρ ζ

def mollified_function_value (ρ : complex_vector_main_multivariable_approximation n → ℝ) (s : ℝ) (w : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : ℝ := ∫ ζ, ρ ζ * w (y + s • ζ)

def top_val (Ω : Set (complex_vector_main_multivariable_approximation n)) (f w : complex_vector_main_multivariable_approximation n → ℝ) : ENNReal := ∫⁻ y in Ω, ENNReal.ofReal (f y * Real.exp (-w y))

def compact_support_test_function (Ω : Set (complex_vector_main_multivariable_approximation n)) (θ : complex_vector_main_multivariable_approximation n → ℂ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω

def second_derivative_axioms : Prop :=
  (∀ (n : ℕ) (f : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n), ContDiffAt ℝ 2 f y → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
    ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation f y v = (star v ⬝ᵥ H.mulVec v).re) ∧
  (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E), ContDiffAt ℝ 2 f (g y) → AnalyticAt ℂ g y →
      complex_hessian_quadratic_form_main_multivariable_approximation (f ∘ g) y v = complex_hessian_quadratic_form_main_multivariable_approximation f (g y) (fderiv ℂ g y v)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ) (f : E → ℝ) (y v : E), ContDiffAt ℝ 2 f y →
    ContDiffAt ℝ 2 χ (f y) → complex_hessian_quadratic_form_main_multivariable_approximation (χ ∘ f) y v =
      deriv χ (f y) * complex_hessian_quadratic_form_main_multivariable_approximation f y v + deriv (deriv χ) (f y) * ‖complex_anti_holomorphic_derivative (fun z => (f z : ℂ)) y v‖ ^ 2) ∧
  ∀ (n : ℕ) (y v : complex_vector_main_multivariable_approximation n), complex_hessian_quadratic_form_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation y v = squared_norm_sum_main_multivariable_approximation v ∧ complex_anti_holomorphic_derivative (fun z => (squared_norm_sum_main_multivariable_approximation z : ℂ)) y v = star y ⬝ᵥ v

def circle_average_identities : Prop :=
  (∀ u : ℂ → ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) → Real.circleAverage u 0 1 - u 0 =
    ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * complex_hessian_quadratic_form_main_multivariable_approximation u z 1) ∧
  ∀ g : ℂ → ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) →
    ∫ z in ball (0 : ℂ) 1, complex_holomorphic_derivative g z 1 = Real.pi * Real.circleAverage (fun z => g z * z) 0 1

def cauchy_integral_torus : Prop := ∀ (n : ℕ) (Ω : Set (complex_vector_main_multivariable_approximation n)), IsOpen Ω →
  (∀ h : complex_vector_main_multivariable_approximation n → ℂ, DifferentiableOn ℂ h Ω → AnalyticOnNhd ℂ h Ω ∧ ∀ y s, 0 < s → ball y s ⊆ Ω →
    ENNReal.ofReal (‖h y‖ ^ 2) * volume (ball y s) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖h z‖ ^ 2)) ∧
  ∀ h : ℕ → complex_vector_main_multivariable_approximation n → ℂ, (∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧
    ∀ z ∈ ball y s, ‖h k z‖ ≤ b) → ∃ (g : complex_vector_main_multivariable_approximation n → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k => h (σ k)) g atTop Ω

def equiv_two_solution_concepts : Prop := ∀ (n : ℕ) (Ω : Set (complex_vector_main_multivariable_approximation n)) (w : complex_vector_main_multivariable_approximation n → ℝ), IsOpen Ω → usc_locally_bounded_below Ω w →
  (viscosity_subsolution Ω w ↔ subharmonic_on_domain Ω w)

def laplace_transform_lipschitz : Prop := ∀ n : ℕ, (∃ ρ : complex_vector_main_multivariable_approximation n → ℝ, radial_mollifier ρ) ∧ ∀ (Ω : Set (complex_vector_main_multivariable_approximation n)) (w ρ : complex_vector_main_multivariable_approximation n → ℝ),
  IsOpen Ω → subharmonic_on_domain Ω w → radial_mollifier ρ → (∀ y ∈ Ω, Tendsto (fun s => mollified_function_value ρ s w y) (𝓝[>] 0) (𝓝 (w y))) ∧
    ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → ContDiffAt ℝ ∞ (mollified_function_value ρ s w) y ∧ w y ≤ mollified_function_value ρ s w y ∧
      ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (mollified_function_value ρ s w) y v

def harmonic_polynomial_approx : Prop := ∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ),
  UpperSemicontinuousOn w (closedBall 0 1) → (∀ y ∈ closedBall 0 1, b ≤ w y) →
  (∀ y ∈ ball 0 1, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y →
    0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
  w 0 ≤ ⨍ y in ball 0 1, w y

def mollified_subsolution_property : Prop := ∀ (n : ℕ) (Ω : Set (complex_vector_main_multivariable_approximation n)) (w ρ : complex_vector_main_multivariable_approximation n → ℝ) (c : ℝ), IsOpen Ω → usc_locally_bounded_below Ω w →
  fully_nonlinear_subsolution Ω c w → radial_mollifier ρ → ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → matrix_determinant_bound_main_multivariable_approximation c (mollified_function_value ρ s w) y

def hessian_eigenvalue_bounds : Prop := ∀ (n : ℕ) (f : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) (c : ℝ), 0 < c → ContDiffAt ℝ 2 f y →
  matrix_determinant_bound_main_multivariable_approximation c f y → (∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation f y v ∧ complex_hessian_quadratic_form_main_multivariable_approximation f y v ≤ directional_second_deriv_sum f y * squared_norm_sum_main_multivariable_approximation v) ∧
    ∀ Λ, directional_second_deriv_sum f y ≤ Λ → ∀ v, c / Λ ^ (n - 1) * squared_norm_sum_main_multivariable_approximation v ≤ complex_hessian_quadratic_form_main_multivariable_approximation f y v

def approximation_on_positive_measure_set : Prop := ∀ (n : ℕ) (y₀ : complex_vector_main_multivariable_approximation n) (r b : ℝ) (w ρ : complex_vector_main_multivariable_approximation n → ℝ), 0 < r → subharmonic_on_domain (ball y₀ r) w →
  (∀ y ∈ ball y₀ r, |w y| ≤ b) → radial_mollifier ρ → ∃ Λ, volume {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    mollified_function_value ρ s w y ≤ w y + Λ * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), directional_second_deriv_sum (mollified_function_value ρ s w) z ≤ Λ} ≠ 0

def uniform_bound_on_negative_subsolution : Prop := ∀ n : ℕ, ∃ κ > 0, ∃ C : NNReal, ∀ k : complex_vector_main_multivariable_approximation n → ℝ, subharmonic_on_domain (ball 0 4) k →
  (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 → top_val (ball 0 1) 1 k ≤ C

def bochner_inequality_main_multivariable_approximation_2 : Prop := ∀ (n : ℕ) (φ : complex_vector_main_multivariable_approximation n → ℝ) (α : Fin n → complex_vector_main_multivariable_approximation n → ℂ), ContDiff ℝ ∞ φ →
  (∀ j, compact_support_test_function univ (α j)) → ∫ y, complex_hessian_quadratic_form_main_multivariable_approximation φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖complex_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation j) - complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k)‖ ^ 2) / 2) * Real.exp (-φ y)

def bochner_inequality_with_compensation : Prop := ∀ (n : ℕ) (φ : complex_vector_main_multivariable_approximation n → ℝ) (α : Fin n → complex_vector_main_multivariable_approximation n → ℂ) (β : complex_vector_main_multivariable_approximation n → ℂ)
  (γ : Fin n → Fin n → complex_vector_main_multivariable_approximation n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → (∀ j, MemLp (α j) 2) → MemLp β 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α j y = 0 ∧ ∀ k, γ j k y = 0) →
  (∀ θ, compact_support_test_function univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) ∧ ∀ j k,
    ∫ y, γ j k y * θ y = -∫ y, (α k y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - α j y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k))) →
  ∫ y, complex_hessian_quadratic_form_main_multivariable_approximation φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖β y - ∑ j, complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) *
      Real.exp (-φ y)

def cauchy_riemann_approximation : Prop := ∀ (n : ℕ) (Ω : Set (complex_vector_main_multivariable_approximation n)) (u : complex_vector_main_multivariable_approximation n → ℂ), IsOpen Ω → LocallyIntegrableOn u Ω →
  (∀ θ, compact_support_test_function Ω θ → ∀ j, ∫ y in Ω, u y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) = 0) →
    ∃ h, DifferentiableOn ℂ h Ω ∧ u =ᵐ[volume.restrict Ω] h

def valuation_bound_def (Ω : Set (complex_vector_main_multivariable_approximation n)) (g : complex_vector_main_multivariable_approximation n → ℂ) (F φ : complex_vector_main_multivariable_approximation n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧ ContinuousOn F Ω ∧
    ∀ y ∈ Ω, 0 ≤ F y ∧ ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation φ y v ∧ ‖complex_holomorphic_derivative g y v‖ ^ 2 ≤ F y * complex_hessian_quadratic_form_main_multivariable_approximation φ y v

def approximation_with_cutoff : Prop := ∀ (n : ℕ) (Ω : Set (complex_vector_main_multivariable_approximation n)) (g : complex_vector_main_multivariable_approximation n → ℂ) (F φ₀ φ ψ : complex_vector_main_multivariable_approximation n → ℝ), IsOpen Ω →
  valuation_bound_def Ω g F φ₀ → ContDiffOn ℝ ∞ φ Ω → ContDiffOn ℝ ∞ ψ Ω →
  (∀ y ∈ Ω, ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y v + 2 * squared_norm_sum_main_multivariable_approximation (fun j => complex_anti_holomorphic_derivative (fun z => (ψ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)) * squared_norm_sum_main_multivariable_approximation v ≤ complex_hessian_quadratic_form_main_multivariable_approximation φ y v) →
  (∃ (η : ℕ → complex_vector_main_multivariable_approximation n → ℝ) (b : ℝ), (∀ k, compact_support_test_function Ω fun z => (η k z : ℂ)) ∧ (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧
    ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧ ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1) →
  top_val Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) < ⊤ → top_val Ω (fun y => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)) (φ - ψ) < ⊤ →
  ∃ h, DifferentiableOn ℂ h Ω ∧ top_val Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) ≤ 2 * top_val Ω F (φ - 2 • ψ)

def compact_approximation : Prop := ∀ (n : ℕ) (Ω Q : Set (complex_vector_main_multivariable_approximation n)) (g : complex_vector_main_multivariable_approximation n → ℂ) (F φ : complex_vector_main_multivariable_approximation n → ℝ),
  admissible_exhaustion Ω → IsCompact Q → Q ⊆ Ω → valuation_bound_def Ω g F φ →
    ∃ h, DifferentiableOn ℂ h (interior Q) ∧ top_val (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ ≤ 2 * top_val Ω F φ

def weighted_approximation : Prop := ∀ (n : ℕ) (Ω : Set (complex_vector_main_multivariable_approximation n)) (g : complex_vector_main_multivariable_approximation n → ℂ) (F φ w : complex_vector_main_multivariable_approximation n → ℝ),
  admissible_exhaustion Ω → subharmonic_on_domain Ω w → valuation_bound_def Ω g F φ →
    ∃ h, DifferentiableOn ℂ h Ω ∧ top_val Ω (fun y => ‖g y - h y‖ ^ 2) (w + φ) ≤ 2 * top_val Ω F (w + φ)

def real_to_complex_approximation : Prop := ∀ n : ℕ, ∃ C, ∀ (v : complex_vector_main_multivariable_approximation n → ℝ) (Λ : ℝ), ContDiffOn ℝ ∞ v (ball 0 3) →
  (∀ y ∈ ball 0 3, ∀ u, |complex_hessian_quadratic_form_main_multivariable_approximation v y u| ≤ Λ * squared_norm_sum_main_multivariable_approximation u) → ∃ P : complex_vector_main_multivariable_approximation n → ℂ, ContDiffOn ℝ ∞ P (ball 0 1) ∧
    ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1, |(P y).re - v y| ≤ C * Λ * ‖y‖ ^ 2 ∧ ∀ u, ‖complex_holomorphic_derivative P y u‖ ≤ C * Λ * ‖y‖ * ‖u‖

def gaussian_decay_holomorphic_function : Prop := ∀ (n : ℕ) (l Λ : ℝ), 0 < n → 0 < l → ∃ C, ∀ R ≥ (3 : ℝ), ∀ v : complex_vector_main_multivariable_approximation n → ℝ,
  ContDiffOn ℝ ∞ v (ball 0 R) → (∀ y ∈ ball 0 R, ∀ u, l * squared_norm_sum_main_multivariable_approximation u ≤ complex_hessian_quadratic_form_main_multivariable_approximation v y u ∧ complex_hessian_quadratic_form_main_multivariable_approximation v y u ≤ Λ * squared_norm_sum_main_multivariable_approximation u) →
    ∃ h : complex_vector_main_multivariable_approximation n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ top_val (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
      ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2)

def covering_approximation_property : Prop := ∀ (n : ℕ) (G : Set (complex_vector_main_multivariable_approximation n)), volume G ≠ 0 → ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∃ (k : ℕ) (y : Fin k → complex_vector_main_multivariable_approximation n), c ≤ k * s ^ (2 * n) ∧ (∀ i, y i ∈ G) ∧
    (Pairwise fun i j => Disjoint (ball (y i) s) (ball (y j) s)) ∧
      ∀ i, ∀ z ∈ ball (y i) s, ∃ a ∈ G, dist z a < ε * s

def weighted_partition_bound (U : Set (complex_vector_main_multivariable_approximation n)) (w ψ : complex_vector_main_multivariable_approximation n → ℝ) : Prop :=
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (g : Fin k → complex_vector_main_multivariable_approximation n → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, compact_support_test_function U (g i) ∧ ∃ y ∈ U, ∀ z ∈ tsupport (g i), τ * m * ‖z - y‖ ^ 2 ≤ 1) ∧
    (Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) ∧
      ∀ i, C * top_val U (fun y => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (g i) y (standard_basis_vector_main_multivariable_approximation j)) ((m : ℝ) • (w + τ • ψ)) <
        ENNReal.ofReal (τ * m) * top_val U (fun y => ‖g i y‖ ^ 2) ((m : ℝ) • (w + τ • ψ))

def ball_weighted_partition_consequence : Prop := ∀ (n : ℕ) (y₀ : complex_vector_main_multivariable_approximation n) (r b c : ℝ) (w : complex_vector_main_multivariable_approximation n → ℝ), 0 < n → 0 < r → 0 < c →
  usc_locally_bounded_below (ball y₀ r) w → (∀ y ∈ ball y₀ r, |w y| ≤ b) → fully_nonlinear_subsolution (ball y₀ r) c w → weighted_partition_bound (ball y₀ r) w 0

def partition_perturbation_invariance : Prop := ∀ (n : ℕ) (y₀ : complex_vector_main_multivariable_approximation n) (r : ℝ) (w ψ : complex_vector_main_multivariable_approximation n → ℝ), ContDiff ℝ ∞ ψ →
  weighted_partition_bound (ball y₀ r) w 0 → weighted_partition_bound (ball y₀ r) w ψ

end bounded_height_framework.main_multivariable_approximation
