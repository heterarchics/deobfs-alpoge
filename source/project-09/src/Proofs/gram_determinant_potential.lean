import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

def braid_vector (G : MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) : complex_vector_main_multivariable_approximation N := fun i => MvPolynomial.eval y (MvPolynomial.pderiv i G)

structure Cone (N n : ℕ) where
  count : ℕ
  cone_dim : ℕ
  eqn : Fin count → MvPolynomial (Fin N) ℂ
  dim : n + 1 + cone_dim = N
  homogeneous : ∀ j, ∃ e, (eqn j).IsHomogeneous e
  smooth : ∀ y : complex_vector_main_multivariable_approximation N, y ≠ 0 → (∀ j, MvPolynomial.eval y (eqn j) = 0) → ∃ μ : Fin cone_dim → Fin count,
    LinearIndependent ℂ (fun a => braid_vector (eqn (μ a)) y) ∧ ∃ h, MvPolynomial.eval y h ≠ 0 ∧
      ∀ j, h * eqn j ∈ Ideal.span (Set.range fun a => eqn (μ a))

def inner_product_of_up_maps_formula {k : ℕ} (B : Fin k → complex_vector_main_multivariable_approximation N) : ℝ := (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det.re

def normalized_schur_complement (y V : complex_vector_main_multivariable_approximation N) : ℝ := (squared_norm_sum_main_multivariable_approximation y * squared_norm_sum_main_multivariable_approximation V - ‖star y ⬝ᵥ V‖ ^ 2) / squared_norm_sum_main_multivariable_approximation y ^ 2

def product_upper_set {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (V : complex_vector_main_multivariable_approximation k) : ℝ := (star V ⬝ᵥ H.mulVec V).re

def smooth_scale_invariant (φ : complex_vector_main_multivariable_approximation N → ℝ) : Prop := ContDiffOn ℝ ∞ φ {0}ᶜ ∧ ∀ (c : ℂ) y, c ≠ 0 → φ (c • y) = φ y

def winding_number_integral (X : ℂ → complex_vector_main_multivariable_approximation N) : ℝ := ∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)

def weighted_log_potential (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (y : complex_vector_main_multivariable_approximation N) (B : Fin (n + 1) → complex_vector_main_multivariable_approximation N) : ℝ :=
  (1 + δ) * Real.log (inner_product_of_up_maps_formula B) - (n + 1 - δ) * Real.log (squared_norm_sum_main_multivariable_approximation y) + φ y

section Classes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def continuous_differentiable_integrable_on_unit_ball (f : ℂ → E) : Prop := ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
  IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1)

def analytic_bounded_on_unit_ball (T : ℝ) (f : ℂ → E) : Prop := AnalyticOnNhd ℂ f (closedBall 0 1) ∧
  (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ T) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ T

end Classes

namespace Cone
variable (C : Cone N n)

def cone_set : Set (complex_vector_main_multivariable_approximation N) := {y | y ≠ 0 ∧ ∀ j, MvPolynomial.eval y (C.eqn j) = 0}

def busemann_retraction_structure (y V : complex_vector_main_multivariable_approximation N) : Prop := ∀ j, braid_vector (C.eqn j) y ⬝ᵥ V = 0

def matrix_submodule_retraction (y : complex_vector_main_multivariable_approximation N) (B : Fin (n + 1) → complex_vector_main_multivariable_approximation N) : Prop :=
  y ∈ C.cone_set ∧ (∀ a, C.busemann_retraction_structure y (B a)) ∧ LinearIndependent ℂ B

def valuation_kernel_log_identity (K : complex_vector_main_multivariable_approximation N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.cone_set ∧
  (∀ y ∈ C.cone_set, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ c : ℂ, c ≠ 0 → K y = (‖c‖ ^ 2 : ℝ) • K (c • y)) ∧
  ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (B : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.matrix_submodule_retraction (X t) (B t)) →
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (inner_product_of_up_maps_formula (B t))) z 1 = product_upper_set (Matrix.of (K (X z))) (deriv X z)

def map_into_cone (X : ℂ → complex_vector_main_multivariable_approximation N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.cone_set

def derivative_bound (x : complex_vector_main_multivariable_approximation N) (D : ℝ) : Prop := ∀ X, C.map_into_cone X → X 0 = x → normalized_schur_complement x (deriv X 0) ≤ D

def circle_average_bound (δ : ℝ) (x : complex_vector_main_multivariable_approximation N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (B : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ B (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.matrix_submodule_retraction (X z) (B z)) →
    weighted_log_potential δ 0 x (B 0) - A ≤ Real.circleAverage (fun z => weighted_log_potential δ 0 (X z) (B z)) 0 1

def orthonormal_frame (X : ℂ → complex_vector_main_multivariable_approximation N) (B : ℂ → Fin n → complex_vector_main_multivariable_approximation N) (L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) 1, C.matrix_submodule_retraction (X z) (Fin.cons (X z) (B z)) ∧
    ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) b = if a = b then 1 else 0

def bounded_orthonormal_frame (T : ℝ) (X : ℂ → complex_vector_main_multivariable_approximation N) (B : ℂ → Fin n → complex_vector_main_multivariable_approximation N) (L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N) : Prop :=
  C.orthonormal_frame X B L ∧ analytic_bounded_on_unit_ball T X ∧ analytic_bounded_on_unit_ball T B ∧ analytic_bounded_on_unit_ball T L

def second_order_expansion (ρ T : ℝ) (X V : ℂ → complex_vector_main_multivariable_approximation N) (Y : ℂ → ℂ → complex_vector_main_multivariable_approximation N) : Prop :=
  (∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ∈ C.cone_set) ∧
  ∃ (W : ℂ → complex_vector_main_multivariable_approximation N) (R : ℂ → ℂ → complex_vector_main_multivariable_approximation N), analytic_bounded_on_unit_ball T W ∧ ∀ t ∈ ball (0 : ℂ) ρ, analytic_bounded_on_unit_ball T (R t) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Y t z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z) ∧
      Y t 0 = X 0 ∧ deriv (Y t) 0 = deriv X 0 + t • deriv V 0

end Cone

structure cone_with_dual_gauss_kernel (N n : ℕ) extends Cone N n where
  cone_connection_matrix : complex_vector_main_multivariable_approximation N → Fin N → Fin N → ℂ
  valuation_membership_property_perturbed_var_map_bounds : toCone.valuation_kernel_log_identity cone_connection_matrix

namespace cone_with_dual_gauss_kernel
variable (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ)

def submodule_x (y V : complex_vector_main_multivariable_approximation N) : ℝ :=
  (1 + δ) * product_upper_set (Matrix.of (C.cone_connection_matrix y)) V - (n + 1 - δ) * normalized_schur_complement y V + complex_hessian_quadratic_form_main_multivariable_approximation φ y V

def good_frame_exists (y : complex_vector_main_multivariable_approximation N) : Prop := ∃ V : Fin n → complex_vector_main_multivariable_approximation N, C.matrix_submodule_retraction y (Fin.cons y V) ∧
  ∑ j, C.submodule_x δ φ y (V j) < n ∧ Real.exp (-φ y) * squared_norm_sum_main_multivariable_approximation y ^ (n + 1) < inner_product_of_up_maps_formula (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N)

def global_good_frame_hypothesis : Prop := smooth_scale_invariant φ ∧ ∀ y ∈ C.cone_set, C.good_frame_exists δ φ y

def infimum_of_admissible_values (y : complex_vector_main_multivariable_approximation N) : ℝ := sInf {a | ∃ ψ, C.global_good_frame_hypothesis δ ψ ∧ ψ y = a}

def weighted_log_integral (X : ℂ → complex_vector_main_multivariable_approximation N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.submodule_x δ φ (X z) (deriv X z)

def defect_term (ε : ℝ) (X : ℂ → complex_vector_main_multivariable_approximation N) : ℝ := normalized_schur_complement (X 0) (deriv X 0) - C.weighted_log_integral δ φ X - ε * winding_number_integral X

def valid_configuration (x : complex_vector_main_multivariable_approximation N) (X : ℂ → complex_vector_main_multivariable_approximation N) : Prop := C.map_into_cone X ∧ (∃ c : ℂ, X 0 = c • x) ∧
  IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball 0 1)

def minimizer_condition (ε : ℝ) (x : complex_vector_main_multivariable_approximation N) (X : ℂ → complex_vector_main_multivariable_approximation N) : Prop :=
  C.valid_configuration x X ∧ ∀ Y, C.valid_configuration x Y → C.defect_term δ φ ε Y ≤ C.defect_term δ φ ε X

def sos_certificate_condition {R : ℕ} (e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) : Prop :=
  (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.cone_set, squared_norm_sum_main_multivariable_approximation y = 1 →
    (∀ i, C.busemann_retraction_structure y fun l => MvPolynomial.eval y (σ i l)) ∧
    (∀ V, C.busemann_retraction_structure y V → V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
    (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).PosDef ∧
    ∀ b : Fin n → complex_vector_main_multivariable_approximation N, C.matrix_submodule_retraction y (Fin.cons y b) →
      (∀ ξ : complex_vector_main_multivariable_approximation N, ξ ⬝ᵥ y = 0 → squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ b j) =
        product_upper_set (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j))
          fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) →
      ∑ j, C.submodule_x δ φ y (b j) ≤ n ∧ Real.exp (-φ y) ≤ inner_product_of_up_maps_formula (Fin.cons y b : Fin (n + 1) → complex_vector_main_multivariable_approximation N)

end cone_with_dual_gauss_kernel

end bounded_height_framework.main_multivariable_approximation
