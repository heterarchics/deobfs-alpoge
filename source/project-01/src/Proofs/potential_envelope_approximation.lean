import Proofs.kahler_cone_potential

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

def admissible_potential_axioms : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.global_good_frame_hypothesis δ fun _ => c) ∧
  (∀ φ, C.global_good_frame_hypothesis δ φ → ∀ᶠ δ' in 𝓝 δ, C.global_good_frame_hypothesis δ' φ) ∧
  (∀ φ, smooth_scale_invariant φ → ∀ y ∈ C.matrix_factorization_consequence, (∀ c : ℂ, c ≠ 0 → C.good_frame_exists δ φ y → C.good_frame_exists δ φ (c • y)) ∧
    (y ∉ C.nondegenerate_locus → C.good_frame_exists δ φ y) ∧ ∀ V, C.busemann_retraction_structure y V → C.eval_2 δ φ y V < 0 → C.good_frame_exists δ φ y) ∧
  ∀ φ, smooth_scale_invariant φ → ∀ S ⊆ C.matrix_factorization_consequence, IsCompact S → (∀ y ∈ S, C.good_frame_exists δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_factorization_consequence →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.busemann_retraction_structure y V → quadratic_defect ψ y V ≤ quadratic_defect φ y V + η * normalized_schur_complement y V) → C.good_frame_exists δ ψ y

def potential_envelope_existence : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ ψ : complex_vector_main_multivariable_approximation N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.global_good_frame_hypothesis δ φ → smooth_scale_invariant ψ → (∀ y ∈ C.matrix_factorization_consequence, ψ y ≤ φ y + η → C.good_frame_exists δ ψ y) →
    ∃ χ, C.global_good_frame_hypothesis δ χ ∧ ∀ y ∈ C.matrix_factorization_consequence, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def potential_local_approximation : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (ψ : complex_vector_main_multivariable_approximation N → ℝ) (y : complex_vector_main_multivariable_approximation N), 0 < n →
  smooth_scale_invariant ψ → C.good_frame_exists δ ψ y → (∀ᶠ z in 𝓝[C.matrix_factorization_consequence] y, ∀ η > 0, ∃ φ, C.global_good_frame_hypothesis δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.global_good_frame_hypothesis δ φ ∧ φ y < ψ y

def local_log_bound_on_cone : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (U : Set (complex_vector_main_multivariable_approximation n)) (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N)
  (c : complex_vector_main_multivariable_approximation n → Fin n → complex_vector_main_multivariable_approximation C.R) (g : complex_vector_main_multivariable_approximation n → ℂ) (w : complex_vector_main_multivariable_approximation n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) ∧ C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (χ t) (c t) ∧
    (∀ j, eval_polynomial_family C.field (χ t) (c t j) = fderiv ℂ χ t (pigeonhole_large_coordinate j)) ∧ g t ≠ 0 ∧
    w t = C.weighted_log_potential δ (C.infimum_of_admissible_values δ) (χ t) (c t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ (χ s)) →
  usc_locally_bounded_below U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, fully_nonlinear_subsolution (ball t r) c w

def log_derivative_and_kernel_bounds : Prop := ∀ (N n M e e' : ℕ) (C : Pair N n) (S Δ : Set (complex_vector_main_multivariable_approximation M)) (a₀ : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), 0 ∉ S → (∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) →
  separated_set_condition S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a₀ i).IsHomogeneous e') →
  (∀ y ∈ C.nondegenerate_locus, ∃ a : Fin M → MvPolynomial (Fin N) ℂ, (fun i => MvPolynomial.eval y (a i)) ∈ S ∧
    ∀ z ∈ C.matrix_factorization_consequence, ∀ i j, MvPolynomial.eval z (a i * a₀ j) = MvPolynomial.eval z (a j * a₀ i)) →
  (∀ y ∈ C.matrix_factorization_consequence, ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a₀ i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.nondegenerate_locus, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a₀ i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.derivative_bound x D

def swap_properties {A : Type} [CommRing A] {r N P : ℕ} (l : Fin N → (Fin r → Fin P) → A) (y : Fin N → A)
    (B : Fin r → Fin P → A) : A := ∑ i, ∑ α, l i α * (y i * det_update_col_def B α)

structure cone_comparison_data {M n : ℕ} (C : Pair (M + 1) n) (Z : abelian_variety_data n) where
  num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  lift : Fin n → Fin C.R → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin C.P) → ℂ
  num_zero : num 0 = Polynomial.C (Z.field_sum_sq_bound ^ 1)
  basis : ∀ p ∈ Z.matrix_factorization_consequence, Z.boltzmann_factor num 1 p ∈ C.nondegenerate_locus ∧ C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (Z.boltzmann_factor num 1 p) fun j => Z.boltzmann_factor (lift j) 1 p
  cons_derivations : ∀ U t, Z.valid_local_branch U t → ∀ ξ ∈ U, ∀ j, fderiv ℂ (fun ζ => Z.boltzmann_factor num 1 (ζ, t ζ)) ξ (pigeonhole_large_coordinate j) =
    eval_polynomial_family C.field (Z.boltzmann_factor num 1 (ξ, t ξ)) (Z.boltzmann_factor (lift j) 1 (ξ, t ξ))
  compare : ∃ B : ℝ, ∀ p ∈ Z.matrix_factorization_consequence, ∀ W, W = C.eval_variable_type (Z.boltzmann_factor num 1 p) (fun j => Z.boltzmann_factor (lift j) 1 p) →
    squared_norm_vector (Z.boltzmann_factor num 1 p) * quadratic_form_entry W ≤ B * (‖swap_properties coeff (Z.boltzmann_factor num 1 p) W‖ ^ 2 * (1 + squared_norm_vector p.1)) ∧
    ‖swap_properties coeff (Z.boltzmann_factor num 1 p) W‖ ^ 2 * (1 + squared_norm_vector p.1) ≤ B * (squared_norm_vector (Z.boltzmann_factor num 1 p) * quadratic_form_entry W)

def product_eval_bound_on_cone : Prop := ∀ (M n e m j : ℕ) (C : Pair (M + 1) n) (Z : abelian_variety_data n) (u : cone_comparison_data C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.matrix_factorization_consequence, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.matrix_factorization_consequence, y = y 0 • Z.boltzmann_factor u.num 1 p) →
  (∀ p ∈ Z.matrix_factorization_consequence, ‖MvPolynomial.eval (Z.boltzmann_factor u.num 1 p) A‖ ^ 2 * squared_norm_vector (Z.boltzmann_factor u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
    c * ‖MvPolynomial.eval (Z.boltzmann_factor u.num 1 p) B‖ ^ 2 * (1 + squared_norm_vector p.1) ^ j) →
  ∀ p ∈ Z.matrix_factorization_consequence, MvPolynomial.eval (Z.boltzmann_factor u.num 1 p) (A * B) ≠ 0 → C.height_bound_with_discriminant_condition δ (Z.boltzmann_factor u.num 1 p)

def log_growth_bound_on_cone : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : abelian_variety_data n) (u : cone_comparison_data C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.matrix_factorization_consequence, ∃ D, ∀ᶠ x in 𝓝 (Z.boltzmann_factor u.num 1 p), C.derivative_bound x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.matrix_factorization_consequence, MvPolynomial.eval p.1 h ≠ 0 →
    C.height_bound_with_discriminant_condition δ' (Z.boltzmann_factor u.num 1 p)) →
  ∃ (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (A : ℝ), Z.admissible_weight_local_bound w ∧ ∀ p ∈ Z.matrix_factorization_consequence, w p ≤ A + (1 + δ) * Real.log (1 + squared_norm_vector p.1) -
    ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (squared_norm_vector (Z.boltzmann_factor u.num 1 p))

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
