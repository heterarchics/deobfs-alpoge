import Proofs.weight_function_modular_axioms

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate compact_support_test_function admissible_exhaustion)

variable {n : ℕ}

def shifted_pair (v a : complex_vector_main_multivariable_approximation n) : ℂ := ∑ j, v j * conj (a j)

def complex_derivative_of_real (f : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) : ℂ := pderiv_addMonoidHom (fun z => (f z : ℂ)) y v

def braid_vector (g : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) : complex_vector_main_multivariable_approximation n := fun j => complex_holomorphic_derivative g y (pigeonhole_large_coordinate j)

def matrix_vector_bilinear_form (a : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (y : complex_vector_main_multivariable_approximation n) : ℂ := ∑ j, pderiv_addMonoidHom (fun z => a z j) y (pigeonhole_large_coordinate j)

def smooth_bump_function (O : Set (complex_vector_main_multivariable_approximation n)) (τ : complex_vector_main_multivariable_approximation n → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ O ∧ ∀ y, 0 ≤ τ y

def skew_adjoint_condition_main_implication_framework (O : Set (complex_vector_main_multivariable_approximation n)) (α : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (γ : Fin n → Fin n → complex_vector_main_multivariable_approximation n → ℂ) : Prop :=
  ∀ θ, compact_support_test_function O θ → ∀ j k,
    ∫ y in O, γ j k y * θ y = -∫ y in O, (α y k * complex_holomorphic_derivative θ y (pigeonhole_large_coordinate j) - α y j * complex_holomorphic_derivative θ y (pigeonhole_large_coordinate k))

def divergence_type_condition (O : Set (complex_vector_main_multivariable_approximation n)) (a : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (b : complex_vector_main_multivariable_approximation n → ℂ) : Prop :=
  ∀ θ, compact_support_test_function O θ → ∫ y in O, b y * θ y = -∫ y in O, ∑ j, a y j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j)

def locally_integrable_adjoint_condition (O : Set (complex_vector_main_multivariable_approximation n)) (u : complex_vector_main_multivariable_approximation n → ℂ) (v : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) : Prop :=
  LocallyIntegrableOn u O ∧ ∀ θ, compact_support_test_function O θ → ∀ j, ∫ y in O, u y * complex_holomorphic_derivative θ y (pigeonhole_large_coordinate j) = -∫ y in O, v y j * θ y

def log_matrix_defect (τ φ : complex_vector_main_multivariable_approximation n → ℝ) (y a : complex_vector_main_multivariable_approximation n) (b : ℂ) : ℝ :=
  (τ y * complex_hessian_quadratic_form_main_multivariable_approximation φ y a - complex_hessian_quadratic_form_main_multivariable_approximation τ y a) * Real.exp (-φ y) - τ y * ‖b‖ ^ 2 * Real.exp (φ y) - 2 * (b * conj (complex_derivative_of_real τ y a)).re

def cross_rel (a z : complex_vector_main_multivariable_approximation (n + 1)) : ℂ := z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)

def pair_shift (a : complex_vector_main_multivariable_approximation (n + 1)) (η : complex_vector_main_multivariable_approximation n) : complex_vector_main_multivariable_approximation (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η

structure directional_derivative_properties : Prop where
  coords : ∀ (n : ℕ) (g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n),
    pderiv_addMonoidHom g y v = ∑ j, v j * pderiv_addMonoidHom g y (pigeonhole_large_coordinate j) ∧ complex_holomorphic_derivative g y v = shifted_pair (braid_vector g y) v
  star : ∀ (n : ℕ) (g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n),
    pderiv_addMonoidHom (fun z => conj (g z)) y v = conj (complex_holomorphic_derivative g y v) ∧ complex_holomorphic_derivative (fun z => conj (g z)) y v = conj (pderiv_addMonoidHom g y v)
  ring : ∀ (n : ℕ) (f g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n), DifferentiableAt ℝ f y → DifferentiableAt ℝ g y →
    pderiv_addMonoidHom (fun z => f z + g z) y v = pderiv_addMonoidHom f y v + pderiv_addMonoidHom g y v ∧ complex_holomorphic_derivative (fun z => f z + g z) y v = complex_holomorphic_derivative f y v + complex_holomorphic_derivative g y v ∧
    pderiv_addMonoidHom (fun z => f z - g z) y v = pderiv_addMonoidHom f y v - pderiv_addMonoidHom g y v ∧ complex_holomorphic_derivative (fun z => f z - g z) y v = complex_holomorphic_derivative f y v - complex_holomorphic_derivative g y v ∧
    pderiv_addMonoidHom (fun z => f z * g z) y v = f y * pderiv_addMonoidHom g y v + pderiv_addMonoidHom f y v * g y ∧
    complex_holomorphic_derivative (fun z => f z * g z) y v = f y * complex_holomorphic_derivative g y v + complex_holomorphic_derivative f y v * g y
  V_smoothness_transfer : ∀ (n : ℕ) (g : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n), DifferentiableAt ℝ g y → (DifferentiableAt ℂ g y ↔ braid_vector g y = 0)
  chain : ∀ (n : ℕ) (h : ℂ → ℂ) (l : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n), DifferentiableAt ℝ h (l y) →
    DifferentiableAt ℂ l y → complex_holomorphic_derivative (fun z => h (l z)) y v = complex_holomorphic_derivative h (l y) 1 * conj (fderiv ℂ l y v)
  real : ∀ (n : ℕ) (χ : ℝ → ℝ) (f : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n), DifferentiableAt ℝ f y →
    DifferentiableAt ℝ χ (f y) → complex_derivative_of_real (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * complex_derivative_of_real f y v
  bound : ∀ (n : ℕ) (f : complex_vector_main_multivariable_approximation n → ℝ) (y v a : complex_vector_main_multivariable_approximation n), ‖complex_derivative_of_real f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ ∧
    ‖shifted_pair v a‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v * squared_norm_sum_main_multivariable_approximation a ∧ ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v ∧ squared_norm_sum_main_multivariable_approximation v ≤ n * ‖v‖ ^ 2
  smooth : ∀ (n : ℕ) (g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n), ContDiffAt ℝ ∞ g y →
    ContDiffAt ℝ ∞ (fun z => pderiv_addMonoidHom g z v) y ∧ ContDiffAt ℝ ∞ (fun z => complex_holomorphic_derivative g z v) y

structure second_order_derivative_properties : Prop where
  cont_diff_product : ∀ (n : ℕ) (f g : complex_vector_main_multivariable_approximation n → ℝ) (c : ℝ) (y v : complex_vector_main_multivariable_approximation n), ContDiffAt ℝ 2 f y → ContDiffAt ℝ 2 g y →
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + g z) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + complex_hessian_quadratic_form_main_multivariable_approximation g y v ∧ complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z - g z) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v - complex_hessian_quadratic_form_main_multivariable_approximation g y v ∧
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => c * f z) y v = c * complex_hessian_quadratic_form_main_multivariable_approximation f y v ∧ complex_hessian_quadratic_form_main_multivariable_approximation (fun _ => c) y v = 0 ∧
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z * g z) y v = f y * complex_hessian_quadratic_form_main_multivariable_approximation g y v + complex_hessian_quadratic_form_main_multivariable_approximation f y v * g y + 2 * (complex_derivative_of_real f y v * conj (complex_derivative_of_real g y v)).re
  deriv_prop : ∀ (n : ℕ) (f g : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n),
    |complex_hessian_quadratic_form_main_multivariable_approximation f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 ∧ (f =ᶠ[𝓝 y] g → complex_hessian_quadratic_form_main_multivariable_approximation f y v = complex_hessian_quadratic_form_main_multivariable_approximation g y v)
  symm : ∀ (n : ℕ) (g : complex_vector_main_multivariable_approximation n → ℂ) (y u v : complex_vector_main_multivariable_approximation n), ContDiffAt ℝ 2 g y →
    complex_holomorphic_derivative (fun z => complex_holomorphic_derivative g z u) y v = complex_holomorphic_derivative (fun z => complex_holomorphic_derivative g z v) y u
  parts : ∀ (n : ℕ) (O : Set (complex_vector_main_multivariable_approximation n)) (g θ : complex_vector_main_multivariable_approximation n → ℂ) (v : complex_vector_main_multivariable_approximation n), IsOpen O → ContDiffOn ℝ ∞ g O → compact_support_test_function O θ →
    compact_support_test_function O (fun z => g z * θ z) ∧ compact_support_test_function O (fun z => conj (θ z)) ∧ compact_support_test_function O (fun z => pderiv_addMonoidHom θ z v) ∧
    compact_support_test_function O (fun z => complex_holomorphic_derivative θ z v) ∧ ∫ y in O, g y * pderiv_addMonoidHom θ y v = -∫ y in O, pderiv_addMonoidHom g y v * θ y ∧
    ∫ y in O, g y * complex_holomorphic_derivative θ y v = -∫ y in O, complex_holomorphic_derivative g y v * θ y
  derivative_finset_sum_laurent_series_derivative : ∀ (n k : ℕ) (t : Fin k → complex_vector_main_multivariable_approximation n → ℝ) (φ : complex_vector_main_multivariable_approximation n → ℝ) (y a : complex_vector_main_multivariable_approximation n) (b : ℂ),
    (∀ i, ContDiffAt ℝ 2 (t i) y) → log_matrix_defect (∑ i, t i) φ y a b = ∑ i, log_matrix_defect (t i) φ y a b
  second_deriv_prop : ∀ (n : ℕ) (τ τ' φ φ' : complex_vector_main_multivariable_approximation n → ℝ) (y a : complex_vector_main_multivariable_approximation n) (b : ℂ),
    (τ =ᶠ[𝓝 y] τ' → φ =ᶠ[𝓝 y] φ' → log_matrix_defect τ φ y a b = log_matrix_defect τ' φ' y a b) ∧ (y ∉ tsupport τ → log_matrix_defect τ φ y a b = 0)

def global_integral_inequality : Prop := ∀ (n : ℕ) (φ τ : complex_vector_main_multivariable_approximation n → ℝ) (α : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (b : complex_vector_main_multivariable_approximation n → ℂ)
  (γ : Fin n → Fin n → complex_vector_main_multivariable_approximation n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ τ → (∀ y, 0 ≤ τ y) → MemLp α 2 → MemLp b 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0 ∧ ∀ j k, γ j k y = 0) →
  (∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0) → skew_adjoint_condition_main_implication_framework univ α γ → divergence_type_condition univ (fun y => Real.exp (-φ y) • α y) b →
    Integrable (fun y => log_matrix_defect τ φ y (α y) (b y)) ∧ ∫ y, log_matrix_defect τ φ y (α y) (b y) ≤ 0

def open_set_integral_inequality : Prop := ∀ (n : ℕ) (O : Set (complex_vector_main_multivariable_approximation n)) (φ τ : complex_vector_main_multivariable_approximation n → ℝ) (α : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (b : complex_vector_main_multivariable_approximation n → ℂ),
  IsOpen O → ContDiffOn ℝ ∞ φ O → smooth_bump_function O τ → MemLp α 2 (volume.restrict O) → MemLp b 2 (volume.restrict O) →
  skew_adjoint_condition_main_implication_framework O α 0 → divergence_type_condition O (fun y => Real.exp (-φ y) • α y) b →
    IntegrableOn (fun y => log_matrix_defect τ φ y (α y) (b y)) O ∧ ∫ y in O, log_matrix_defect τ φ y (α y) (b y) ≤ 0

def smooth_partition_of_unity_order_weight_and_properties_2 : Prop := ∀ (n : ℕ) (B : Set (complex_vector_main_multivariable_approximation n)) (τ : complex_vector_main_multivariable_approximation n → ℝ), IsOpen B → smooth_bump_function B τ →
  ∃ (k : ℕ) (O : Fin k → Set (complex_vector_main_multivariable_approximation n)) (t : Fin k → complex_vector_main_multivariable_approximation n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ smooth_bump_function (O i) (t i)) ∧ τ = ∑ i, t i

def langlands_T_sequence_bounds : Prop := ∀ (n : ℕ) (B Q : Set (complex_vector_main_multivariable_approximation n)), admissible_exhaustion B → IsCompact Q → Q ⊆ B →
  ∃ (G : Set (complex_vector_main_multivariable_approximation n)) (κ : complex_vector_main_multivariable_approximation n → ℝ), IsOpen G ∧ Q ⊆ G ∧ IsCompact (closure G) ∧ closure G ⊆ B ∧
    ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation κ y v) ∧
    ∀ y ∈ B \ G, 1 ≤ κ y ∧ ∀ v, squared_norm_sum_main_multivariable_approximation v ≤ complex_hessian_quadratic_form_main_multivariable_approximation κ y v

def refined_bump_function_existence : Prop := ∀ (n : ℕ) (B Q : Set (complex_vector_main_multivariable_approximation n)) (τ : complex_vector_main_multivariable_approximation n → ℝ), admissible_exhaustion B → IsCompact Q → Q ⊆ B →
  ContDiffOn ℝ ∞ τ B → (∀ y ∈ B, 0 < τ y) → ∃ (G W : Set (complex_vector_main_multivariable_approximation n)) (τ' : complex_vector_main_multivariable_approximation n → ℝ), IsOpen G ∧ IsOpen W ∧ Q ⊆ G ∧
    G ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ B ∧ smooth_bump_function W τ' ∧ EqOn τ' τ G ∧ ∀ ε > (0 : ℝ), ∃ κ : complex_vector_main_multivariable_approximation n → ℝ,
      ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation κ y v) ∧
      ∀ y ∈ W \ G, Real.exp (-κ y) ≤ ε ∧ ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation τ' y v ≤ τ' y * complex_hessian_quadratic_form_main_multivariable_approximation κ y v + ε * squared_norm_sum_main_multivariable_approximation v

def divisor_tree_data : Prop := ∀ (n : ℕ) (s : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) (L : ℝ), ContDiffAt ℝ 2 s y → s y ≤ 0 →
  Real.exp (s y) * (3 - s y - Real.exp (s y) + 4 * Real.exp (-s y)) ≤ 8 ∧ (0 ≤ L → 0 ≤ L + complex_hessian_quadratic_form_main_multivariable_approximation s y v →
    L + complex_hessian_quadratic_form_main_multivariable_approximation s y v ≤ (3 - s y - Real.exp (s y)) * L - complex_hessian_quadratic_form_main_multivariable_approximation (fun z => 3 - s z - Real.exp (s z)) y v -
      ‖complex_derivative_of_real (fun z => 3 - s z - Real.exp (s z)) y v‖ ^ 2 / (4 * Real.exp (-s y)))

def log_smoothness_and_hessian : Prop := ∀ (n : ℕ) (y : complex_vector_main_multivariable_approximation n) (δ : ℝ), 0 < δ →
  (∀ (ι : Type) [Fintype ι] (G : complex_vector_main_multivariable_approximation n → ι → ℂ), (∀ i, AnalyticAt ℂ (fun z => G z i) y) →
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (G z))) y ∧ ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (G z))) y v) ∧
  ∀ l : complex_vector_main_multivariable_approximation n → ℂ, AnalyticAt ℂ l y → ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v = δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2

def main_sieve_estimate : Prop := ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧
  ∀ z, ‖1 + z * h z‖ ≤ 1 ∧ ‖complex_holomorphic_derivative h z 1‖ ≤ c / ε ^ 2 ∧ (ε / 2 ≤ ‖z‖ → 1 + z * h z = 0)

def polynomial_nonvanishing_decomposition : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ B : ℕ → Set (complex_vector_main_multivariable_approximation n), Monotone B ∧
  ⋃ k, B k = {ξ | MvPolynomial.eval ξ Δ ≠ 0} ∧
  ∀ k, admissible_exhaustion (B k) ∧ IsCompact (closure (B k)) ∧ closure (B k) ⊆ {ξ | MvPolynomial.eval ξ Δ ≠ 0}

def good_weight_condition : Prop := ∀ (n : ℕ) (a : complex_vector_main_multivariable_approximation (n + 1)),
  (∀ z, AnalyticAt ℂ (cross_rel a) z ∧ ‖cross_rel a z‖ ^ 2 ≤ (1 + squared_norm_sum_main_multivariable_approximation a) * (1 + squared_norm_sum_main_multivariable_approximation z) ∧ (cross_rel a z = 0 ↔ pair_shift a (Fin.tail z) = z) ∧
    squared_norm_sum_main_multivariable_approximation z = ‖z 0‖ ^ 2 + squared_norm_sum_main_multivariable_approximation (Fin.tail z : complex_vector_main_multivariable_approximation n)) ∧ Differentiable ℂ (pair_shift a) ∧
  ∀ (G : complex_vector_main_multivariable_approximation n → ℝ≥0∞) (ε : ℝ),
    ∫⁻ z in {z | ‖cross_rel a z‖ < ε}, G (Fin.tail z) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η

def supremum_exp_log_identity : Prop := ∀ (w : ℂ) (q c t : ℝ) (m : ℕ), 0 ≤ q → 0 ≤ c → 0 < t →
  ⨆ k : ℕ, ENNReal.ofReal (‖w‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + q) + m * Real.log t))) =
    ‖w‖ₑ ^ 2 * (ENNReal.ofReal q ^ (-c) * ENNReal.ofReal (t ^ m)⁻¹)

def witt_vector_valuation_span : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (ψ : Y → ℝ) (c : ℝ)
  (T : Set (Y → complex_vector_main_multivariable_approximation n)) (a : Y → complex_vector_main_multivariable_approximation n), AEStronglyMeasurable ψ μ → (∀ᵐ x ∂μ, |ψ x| ≤ c) → (∀ t ∈ T, MemLp t 2 μ) →
  MemLp a 2 μ → ∃ α : Y → complex_vector_main_multivariable_approximation n, MemLp α 2 μ ∧ (∀ t ∈ T, ∫ x, shifted_pair (α x) (t x) ∂μ = 0) ∧
    ∫ x, squared_norm_sum_main_multivariable_approximation (α x) * Real.exp (-ψ x) ∂μ ≤ ∫ x, squared_norm_sum_main_multivariable_approximation (a x) * Real.exp (ψ x) ∂μ ∧
    ∀ v : Y → complex_vector_main_multivariable_approximation n, MemLp v 2 μ → (∀ t ∈ T, ∫ x, shifted_pair (v x) (t x) ∂μ = 0) →
      ∫ x, shifted_pair (v x) (a x) ∂μ = ∫ x, shifted_pair (v x) (Real.exp (-ψ x) • α x) ∂μ

def bounded_linear_functional_representation : Prop := ∀ (Y V : Type) [MeasurableSpace Y] [AddCommGroup V] [Module ℂ V] (μ : Measure Y)
  (D : V → Y → ℂ) (Λ : V →ₗ[ℂ] ℂ) (M : ℝ), 0 ≤ M → (∀ a, MemLp (D a) 2 μ) → (∀ a a', D (a + a') =ᵐ[μ] D a + D a') →
  (∀ (c : ℂ) (a : V), D (c • a) =ᵐ[μ] c • D a) → (∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂μ) →
    ∃ h : Y → ℂ, MemLp h 2 μ ∧ ∫ x, ‖h x‖ ^ 2 ∂μ ≤ M ∧ ∀ a, Λ a = ∫ x, h x * D a x ∂μ

def circuit_complexity_encoding : Prop := ∀ P : ℕ → (ℕ → ℕ) → Prop,
  (∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ)) →
  (∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ → P i ν') → ∃ ν, StrictMono ν ∧ ∀ i, P i ν

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
