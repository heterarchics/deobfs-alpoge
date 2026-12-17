import Proofs.cone_analytic_jacobian
import Proofs.implicit_function_branch_weight

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation

def admissible_potential_axioms : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.global_good_frame_hypothesis δ fun _ => c) ∧
  (∀ φ, C.global_good_frame_hypothesis δ φ → ∀ᶠ δ' in 𝓝 δ, C.global_good_frame_hypothesis δ' φ) ∧
  (∀ φ, smooth_scale_invariant φ → ∀ y ∈ C.matrix_factorization_consequence, (∀ c : ℂ, c ≠ 0 → C.good_frame_exists δ φ y → C.good_frame_exists δ φ (c • y)) ∧
    ∀ V, C.busemann_retraction_structure y V → C.eval_2 δ φ y V < 0 → C.good_frame_exists δ φ y) ∧
  ∀ φ, smooth_scale_invariant φ → ∀ S ⊆ C.matrix_factorization_consequence, IsCompact S → (∀ y ∈ S, C.good_frame_exists δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_factorization_consequence →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.busemann_retraction_structure y V → quadratic_defect ψ y V ≤ quadratic_defect φ y V + η * normalized_schur_complement y V) → C.good_frame_exists δ ψ y

def cone_approximation_property_main_multivariable_approximation : Prop := ∀ (N n : ℕ) (C : Cone N n) (f : complex_vector_main_multivariable_approximation N → ℝ), smooth_scale_invariant f → ∀ η > 0,
  ∃ g : complex_vector_main_multivariable_approximation N → ℝ, smooth_scale_invariant g ∧ (∀ y, y ≠ 0 → |g y| ≤ η ∧ ∀ V, |quadratic_defect g y V| ≤ η * normalized_schur_complement y V) ∧
    ∀ y ∈ C.matrix_factorization_consequence, f y + g y = 0 → ∃ V, C.busemann_retraction_structure y V ∧ fderiv ℝ (f + g) y V ≠ 0

def potential_envelope_existence : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ ψ : complex_vector_main_multivariable_approximation N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.global_good_frame_hypothesis δ φ → smooth_scale_invariant ψ → (∀ y ∈ C.matrix_factorization_consequence, ψ y ≤ φ y + η → C.good_frame_exists δ ψ y) →
    ∃ χ, C.global_good_frame_hypothesis δ χ ∧ ∀ y ∈ C.matrix_factorization_consequence, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def potential_local_approximation : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (ψ : complex_vector_main_multivariable_approximation N → ℝ) (y : complex_vector_main_multivariable_approximation N), 0 < n →
  smooth_scale_invariant ψ → C.good_frame_exists δ ψ y → (∀ᶠ z in 𝓝[C.matrix_factorization_consequence] y, ∀ η > 0, ∃ φ, C.global_good_frame_hypothesis δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.global_good_frame_hypothesis δ φ ∧ φ y < ψ y

def main_implication_framework : Prop := ∀ (N n : ℕ) (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N) (t₀ : complex_vector_main_multivariable_approximation n) (ψ : complex_vector_main_multivariable_approximation n → ℝ), AnalyticAt ℂ χ t₀ →
  LinearIndependent ℂ (analytic_jacobian_extension χ t₀) → (∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t) →
    ∃ φ, smooth_scale_invariant φ ∧ ∀ᶠ t in 𝓝 t₀, φ (χ t) = ψ t

def local_log_bound_on_cone : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (U : Set (complex_vector_main_multivariable_approximation n)) (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N)
  (g : complex_vector_main_multivariable_approximation n → ℂ) (w : complex_vector_main_multivariable_approximation n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U → AnalyticOnNhd ℂ g U →
  (∀ t ∈ U, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) ∧ g t ≠ 0 ∧
    w t = weighted_log_potential δ (C.infimum_of_admissible_values δ) (χ t) (analytic_jacobian_extension χ t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ (χ s)) →
  usc_locally_bounded_below U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, fully_nonlinear_subsolution (ball t r) c w

def commutative_image_property {N : ℕ} (S : Set (complex_vector_main_multivariable_approximation N)) : Prop := ∀ f : ℂ → complex_vector_main_multivariable_approximation N, Differentiable ℂ f → (∀ z, f z ∈ S) →
  ∀ z w i j, f z i * f w j = f z j * f w i

def star_closed_conic_set_def {N : ℕ} (S : Set (complex_vector_main_multivariable_approximation N)) : Prop :=
  0 ∉ S ∧ IsClosed (insert 0 S) ∧ ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S

def transcendence_height_bounds_2 : Prop := ∀ (N : ℕ) (S : Set (complex_vector_main_multivariable_approximation N)), star_closed_conic_set_def S → commutative_image_property S → ∃ D, ∀ X : ℂ → complex_vector_main_multivariable_approximation N,
  DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → normalized_schur_complement (X 0) (deriv X 0) ≤ D

def log_derivative_and_kernel_bounds : Prop := ∀ (N n M e : ℕ) (C : Cone N n) (S : Set (complex_vector_main_multivariable_approximation M)) (a : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), star_closed_conic_set_def S → commutative_image_property S → 0 < e →
  (∀ i, (b i).IsHomogeneous e) → (∀ y ∈ C.matrix_factorization_consequence, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.matrix_factorization_consequence, MvPolynomial.eval y h ≠ 0 → ∃ D, ∀ᶠ x in 𝓝 y, C.derivative_bound x D

def swap_properties {R : Type} [CommRing R] {k N : ℕ} (l : Fin N → (Fin k → Fin N) → R) (y : Fin N → R)
    (B : Fin k → Fin N → R) : R := ∑ i, ∑ α, l i α * (y i * det_update_col_def B α)

structure cone_comparison_data {M n : ℕ} (C : Cone (M + 1) n) (Z : abelian_variety_data n) where
  e : ℕ
  num : Fin (n + 1) → Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ
  num_zero : num 0 0 = Polynomial.C (Z.field_sum_sq_bound ^ e)
  frame : ∀ p ∈ Z.matrix_factorization_consequence, C.matrix_submodule_retraction (Z.boltzmann_factor (num 0) e p) fun a => Z.boltzmann_factor (num a) e p
  cons_derivations : ∀ U t, Z.valid_local_branch U t → ∀ ξ ∈ U,
    analytic_jacobian_extension (fun ζ => Z.boltzmann_factor (num 0) e (ζ, t ζ)) ξ = fun a => Z.boltzmann_factor (num a) e (ξ, t ξ)
  compare : ∃ B : ℝ, ∀ p ∈ Z.matrix_factorization_consequence,
    squared_norm_vector (Z.boltzmann_factor (num 0) e p) * quadratic_form_entry (fun a => Z.boltzmann_factor (num a) e p) ≤
      B * (‖swap_properties coeff (Z.boltzmann_factor (num 0) e p) fun a => Z.boltzmann_factor (num a) e p‖ ^ 2 * (1 + squared_norm_vector p.1)) ∧
    ‖swap_properties coeff (Z.boltzmann_factor (num 0) e p) fun a => Z.boltzmann_factor (num a) e p‖ ^ 2 * (1 + squared_norm_vector p.1) ≤
      B * (squared_norm_vector (Z.boltzmann_factor (num 0) e p) * quadratic_form_entry fun a => Z.boltzmann_factor (num a) e p)

def cone_comparison_data.evaluation_2 {M n : ℕ} {C : Cone (M + 1) n} {Z : abelian_variety_data n} (u : cone_comparison_data C Z) (p : complex_vector_main_multivariable_approximation n × ℂ) :
    complex_vector_main_multivariable_approximation (M + 1) := Z.boltzmann_factor (u.num 0) u.e p

def product_eval_bound_on_cone : Prop := ∀ (M n e m j : ℕ) (C : Cone (M + 1) n) (Z : abelian_variety_data n) (u : cone_comparison_data C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.matrix_factorization_consequence, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.matrix_factorization_consequence, y = y 0 • u.evaluation_2 p) →
  (∀ p ∈ Z.matrix_factorization_consequence, ‖MvPolynomial.eval (u.evaluation_2 p) A‖ ^ 2 * squared_norm_vector (u.evaluation_2 p) ^ ((n + 2) * m) ≤
    c * ‖MvPolynomial.eval (u.evaluation_2 p) B‖ ^ 2 * (1 + squared_norm_vector p.1) ^ j) →
  ∀ p ∈ Z.matrix_factorization_consequence, MvPolynomial.eval (u.evaluation_2 p) (A * B) ≠ 0 → C.height_bound_with_discriminant_condition δ (u.evaluation_2 p)

def log_growth_bound_on_cone : Prop := ∀ (M n : ℕ) (C : Cone (M + 1) n) (Z : abelian_variety_data n) (u : cone_comparison_data C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.matrix_factorization_consequence, ∃ D, ∀ᶠ x in 𝓝 (u.evaluation_2 p), C.derivative_bound x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.matrix_factorization_consequence, MvPolynomial.eval p.1 h ≠ 0 →
    C.height_bound_with_discriminant_condition δ' (u.evaluation_2 p)) →
  ∃ (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (A : ℝ), Z.admissible_weight_local_bound w ∧
    ∀ p ∈ Z.matrix_factorization_consequence, w p ≤ A + (1 + δ) * Real.log (1 + squared_norm_vector p.1) - (n + 2 : ℕ) * Real.log (squared_norm_vector (u.evaluation_2 p))

end bounded_height_framework_2.main_multivariable_approximation
