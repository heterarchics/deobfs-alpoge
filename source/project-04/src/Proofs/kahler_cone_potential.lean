import Proofs.multivariable_approximation

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

def eval_polynomial_family {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R) : complex_vector_main_multivariable_approximation P :=
  fun l => ∑ i, c i * MvPolynomial.eval y (σ i l)

structure Pair (N n : ℕ) extends Cone N n where
  R : ℕ
  P : ℕ
  s : ℕ
  e : ℕ
  k : ℕ
  field : Fin R → Fin N → MvPolynomial (Fin N) ℂ
  value : Fin R → Fin P → MvPolynomial (Fin N) ℂ
  euler : Fin P → MvPolynomial (Fin N) ℂ
  iterated_boundary_list : Fin s → MvPolynomial (Fin N) ℂ
  degrees : (∀ i l, (field i l).IsHomogeneous e) ∧ (∀ i a, (value i a).IsHomogeneous (e + k)) ∧
    ∀ a, (euler a).IsHomogeneous (k + 1)
  step_bound_transfer : ∀ i l, ∃ A : Fin s → MvPolynomial (Fin N) ℂ, ∀ y ∈ toCone.cone_set,
    MvPolynomial.eval y (∑ j, field i j * MvPolynomial.pderiv j (iterated_boundary_list l)) = MvPolynomial.eval y (∑ l', A l' * iterated_boundary_list l')
  fibre : ∀ y ∈ toCone.cone_set, (∀ c, toCone.busemann_retraction_structure y (eval_polynomial_family field y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (value i a)).rank = n + 1 ∧
    (∀ c, eval_polynomial_family value y c = 0 → eval_polynomial_family field y c = 0) ∧
    (∃ c, eval_polynomial_family field y c = y ∧ eval_polynomial_family value y c = fun a => MvPolynomial.eval y (euler a)) ∧
    ((∀ V, toCone.busemann_retraction_structure y V → ∃ c, eval_polynomial_family field y c = V) ↔ ∃ l, MvPolynomial.eval y (iterated_boundary_list l) ≠ 0)

namespace Pair
variable (C : Pair N n)

def nondegenerate_locus : Set (complex_vector_main_multivariable_approximation N) := {y ∈ C.cone_set | ∃ l, MvPolynomial.eval y (C.iterated_boundary_list l) ≠ 0}

def weierstrass_triple (y : complex_vector_main_multivariable_approximation N) (c : Fin n → complex_vector_main_multivariable_approximation C.R) : Fin (n + 1) → complex_vector_main_multivariable_approximation C.P :=
  Fin.cons (fun a => MvPolynomial.eval y (C.euler a)) fun j => eval_polynomial_family C.value y (c j)

def polynomial_basis_property (y : complex_vector_main_multivariable_approximation N) (c : Fin n → complex_vector_main_multivariable_approximation C.R) : Prop := y ∈ C.cone_set ∧ LinearIndependent ℂ (C.weierstrass_triple y c)

def weighted_log_potential (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (y : complex_vector_main_multivariable_approximation N) (c : Fin n → complex_vector_main_multivariable_approximation C.R) : ℝ :=
  (1 + δ) * Real.log (gram_matrix_of_function (C.weierstrass_triple y c)) - ((n + 1) * (C.k + 1) - δ) * Real.log (squared_norm_sum_main_multivariable_approximation y) + φ y

def kahler_metric_condition (K : complex_vector_main_multivariable_approximation N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.cone_set ∧
  (∀ y ∈ C.cone_set, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ a : ℂ, a ≠ 0 → K y = (‖a‖ ^ 2 : ℝ) • K (a • y)) ∧
  ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.polynomial_basis_property (X t) (c t)) →
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (gram_matrix_of_function (C.weierstrass_triple (X t) (c t)))) z 1 = product_upper_set (Matrix.of (K (X z))) (deriv X z)

def local_chart_compatibility (X : ℂ → complex_vector_main_multivariable_approximation N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.nondegenerate_locus

def derivative_bound (x : complex_vector_main_multivariable_approximation N) (D : ℝ) : Prop := ∀ X, C.local_chart_compatibility X → X 0 = x → normalized_schur_complement x (deriv X 0) ≤ D

def submeanish_property (δ : ℝ) (x : complex_vector_main_multivariable_approximation N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ c (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.polynomial_basis_property (X z) (c z)) →
    C.weighted_log_potential δ 0 x (c 0) - A ≤ Real.circleAverage (fun z => C.weighted_log_potential δ 0 (X z) (c z)) 0 1

def orthonormal_frame_condition (T : ℝ) (X : ℂ → complex_vector_main_multivariable_approximation N) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R) (L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set ∧ ∀ a b, L z a ⬝ᵥ C.weierstrass_triple (X z) (c z) b = if a = b then 1 else 0) ∧
    analytic_bounded_on_unit_ball T X ∧ analytic_bounded_on_unit_ball T c ∧ analytic_bounded_on_unit_ball T L

def from_rows_cols_matrix_identities (x : complex_vector_main_multivariable_approximation N) (A : ℝ) : Prop := ∀ c : Fin n → complex_vector_main_multivariable_approximation C.R, gram_matrix_of_function (C.weierstrass_triple x c) ≤
  Real.exp A * squared_norm_sum_main_multivariable_approximation x ^ ((n + 1) * C.k) * gram_matrix_of_function (Fin.cons x fun j => eval_polynomial_family C.field x (c j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)

end Pair

structure kahler_pair (N n : ℕ) extends Pair N n where
  gauss_sum_quadratic : complex_vector_main_multivariable_approximation N → Fin N → Fin N → ℂ
  valuation_membership_property_perturbed_var_map_bounds : toPair.kahler_metric_condition gauss_sum_quadratic

namespace kahler_pair
variable (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ)

def submodule_x (y V : complex_vector_main_multivariable_approximation N) : ℝ :=
  (1 + δ) * product_upper_set (Matrix.of (C.gauss_sum_quadratic y)) V - ((n + 1) * (C.k + 1) - δ) * normalized_schur_complement y V + complex_hessian_quadratic_form_main_multivariable_approximation φ y V

def good_frame_exists (y : complex_vector_main_multivariable_approximation N) : Prop := ∃ c, C.polynomial_basis_property y c ∧ ∑ j, C.submodule_x δ φ y (eval_polynomial_family C.field y (c j)) < n ∧
  Real.exp (-φ y) * squared_norm_sum_main_multivariable_approximation y ^ ((n + 1) * (C.k + 1)) < gram_matrix_of_function (C.weierstrass_triple y c)

def global_good_frame_hypothesis : Prop := smooth_scale_invariant φ ∧ ∀ y ∈ C.cone_set, C.good_frame_exists δ φ y

def infimum_of_admissible_values (y : complex_vector_main_multivariable_approximation N) : ℝ := sInf {a | ∃ ψ, C.global_good_frame_hypothesis δ ψ ∧ ψ y = a}

def weighted_log_integral (X : ℂ → complex_vector_main_multivariable_approximation N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.submodule_x δ φ (X z) (deriv X z)

def modified_energy_functional (ε : ℝ) (X : ℂ → complex_vector_main_multivariable_approximation N) : ℝ := normalized_schur_complement (X 0) (deriv X 0) - C.weighted_log_integral δ φ X - ε * winding_number_integral X

def valid_params_structure (x : complex_vector_main_multivariable_approximation N) (X : ℂ → complex_vector_main_multivariable_approximation N) : Prop := C.toPair.local_chart_compatibility X ∧ (∃ a : ℂ, X 0 = a • x) ∧
  IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball 0 1)

def minimizer_condition (ε : ℝ) (x : complex_vector_main_multivariable_approximation N) (X : ℂ → complex_vector_main_multivariable_approximation N) : Prop :=
  C.valid_params_structure x X ∧ ∀ Y, C.valid_params_structure x Y → C.modified_energy_functional δ φ ε Y ≤ C.modified_energy_functional δ φ ε X

def sos_certificate_condition (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) : Prop := ∀ y ∈ C.cone_set, squared_norm_sum_main_multivariable_approximation y = 1 →
  (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j)).PosDef ∧ ∀ c, C.polynomial_basis_property y c →
    (∀ ξ : complex_vector_main_multivariable_approximation C.P, (ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.euler a)) = 0 → squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ eval_polynomial_family C.value y (c j)) =
      product_upper_set (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j))
        fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.value i a)) →
    ∑ j, C.submodule_x δ φ y (eval_polynomial_family C.field y (c j)) ≤ n ∧ Real.exp (-φ y) ≤ gram_matrix_of_function (C.weierstrass_triple y c)

end kahler_pair

def regularity_conditions : Prop := ∀ (N n : ℕ) (C : Pair N n), ∀ y ∈ C.cone_set, (∃ c, C.polynomial_basis_property y c) ∧
  (∀ c, C.polynomial_basis_property y c → (∀ b, ∃ (a₀ : ℂ) (a : Fin n → ℂ), eval_polynomial_family C.value y b = a₀ • C.weierstrass_triple y c 0 +
      ∑ j, a j • eval_polynomial_family C.value y (c j) ∧ eval_polynomial_family C.field y b = a₀ • y + ∑ j, a j • eval_polynomial_family C.field y (c j)) ∧
    (y ∈ C.nondegenerate_locus ↔ C.matrix_submodule_retraction y (Fin.cons y fun j => eval_polynomial_family C.field y (c j)))) ∧
  (y ∈ C.nondegenerate_locus → (∀ a : ℂ, a ≠ 0 → a • y ∈ C.nondegenerate_locus) ∧ ∃ A, ∀ᶠ x in 𝓝[C.cone_set] y, C.from_rows_cols_matrix_identities x A) ∧
  ∀ (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N) (t₀ : complex_vector_main_multivariable_approximation n), AnalyticAt ℂ χ t₀ → χ t₀ = y → y ∈ C.nondegenerate_locus →
    (∀ᶠ t in 𝓝 t₀, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t)) → ∃ c : complex_vector_main_multivariable_approximation n → Fin n → complex_vector_main_multivariable_approximation C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.polynomial_basis_property (χ t) (c t) ∧ ∀ j, eval_polynomial_family C.field (χ t) (c t j) = fderiv ℂ χ t (pigeonhole_large_coordinate j)

def gauss_norm : Prop := ∀ (N n : ℕ) (C : Pair N n), ∃ K, C.kahler_metric_condition K

def differential_operator_axiom_holds : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), smooth_scale_invariant φ →
  (∃ H : complex_vector_main_multivariable_approximation N → Fin N → Fin N → ℂ, ContinuousOn H C.cone_set ∧ ∀ y ∈ C.cone_set, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.submodule_x δ φ y V = product_upper_set (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.cone_set, |φ y| ≤ b ∧ ∀ V, |C.submodule_x δ φ y V| ≤ b * normalized_schur_complement y V ∧ |complex_hessian_quadratic_form_main_multivariable_approximation φ y V| ≤ b * normalized_schur_complement y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.submodule_x δ φ (c • y) (c • V + a • y) = C.submodule_x δ φ y V) ∧
  (∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.polynomial_basis_property (X t) (c t)) → ContDiffAt ℝ 2 (fun t => C.weighted_log_potential δ φ (X t) (c t)) z ∧
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => C.weighted_log_potential δ φ (X t) (c t)) z 1 = C.submodule_x δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ c (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.polynomial_basis_property (X z) (c z)) → C.weighted_log_integral δ φ X =
      Real.circleAverage (fun z => C.weighted_log_potential δ φ (X z) (c z)) 0 1 - C.weighted_log_potential δ φ (X 0) (c 0)

def scaling_log_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), smooth_scale_invariant φ → ∃ b, ∀ x X,
  C.valid_params_structure x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.valid_params_structure x (fun z => X (r * z)) ∧
    winding_number_integral (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) ∧
    |C.weighted_log_integral δ φ X - C.weighted_log_integral δ φ fun z => X (r * z)| ≤ b * winding_number_integral X * (-Real.log r)

def scaling_limit_existence : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℂ → complex_vector_main_multivariable_approximation N), HasGoodLimit X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c L, C.orthonormal_frame_condition T (fun z => X (r * z)) c L

def limit_closure_of_admissible : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℕ → ℂ → complex_vector_main_multivariable_approximation N) (Y : ℂ → complex_vector_main_multivariable_approximation N), (∀ i, C.local_chart_compatibility (X i)) →
  TendstoLocallyUniformlyOn X Y atTop (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0) → Y 0 ∈ C.nondegenerate_locus → C.local_chart_compatibility Y

def cone_approximation_existence : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (x : complex_vector_main_multivariable_approximation N) (D : ℝ), smooth_scale_invariant φ →
  x ∈ C.nondegenerate_locus → C.toPair.derivative_bound x D → C.toPair.submeanish_property δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.minimizer_condition δ φ ε x X ∧
    ε * (1 + winding_number_integral X) ≤ η ∧ C.weighted_log_integral δ φ X ≤ D

def integrality_condition_valuation_transcendence : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (x : complex_vector_main_multivariable_approximation N) (ε : ℝ) (X : ℂ → complex_vector_main_multivariable_approximation N),
  smooth_scale_invariant φ → 0 < ε → C.minimizer_condition δ φ ε x X →
    ∃ Y, HasGoodLimit Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.cone_set

def exponential_twist_preservation : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ T', ∀ X c L (η : ℂ → ℂ) B M B' M', C.orthonormal_frame_condition T X c L →
  AnalyticOnNhd ℂ η (closedBall 0 1) → C.bounded_orthonormal_frame T X B M → C.bounded_orthonormal_frame T (fun z => exp (η z) • X z) B' M' →
    ∃ L', C.orthonormal_frame_condition T' (fun z => exp (η z) • X z) c L'

def term_type_abbrev : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), C.global_good_frame_hypothesis δ φ →
  ∃ h, C.sos_certificate_condition δ φ h

def uniform_integral_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), C.global_good_frame_hypothesis δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X c L, C.orthonormal_frame_condition T X c L → (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1) → ∃ b : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R, analytic_bounded_on_unit_ball T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.polynomial_basis_property (X z) (b z)) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.submodule_x δ φ (X z) (eval_polynomial_family C.field (X z) (b z j)) ≤ n ∧
      ∑ j, normalized_schur_complement (X z) (eval_polynomial_family C.field (X z) (b z j)) ≤ A ∧ Real.exp (-φ (X z)) ≤ gram_matrix_of_function (C.weierstrass_triple (X z) (b z))) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X t) (t • eval_polynomial_family C.field (X t) (b t j))) z 1 ≤ A * (1 + winding_number_integral X)

def derivation_kernel_condition : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ E : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation C.R → complex_vector_main_multivariable_approximation N, ∀ y, ‖y‖ ≤ T →
  E (y, 0) = y ∧ (∀ c, fderiv ℂ E (y, 0) (0, c) = eval_polynomial_family C.field y c) ∧ ∀ c ∈ closedBall (0 : complex_vector_main_multivariable_approximation C.R) ρ,
    AnalyticAt ℂ E (y, c) ∧ (y ∈ C.cone_set → E (y, c) ∈ insert 0 C.cone_set) ∧ (y ∈ C.nondegenerate_locus → E (y, c) ∈ insert 0 C.nondegenerate_locus)

def fiberwise_deformation : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X c L (b : ℂ → complex_vector_main_multivariable_approximation C.R),
  C.orthonormal_frame_condition T X c L → analytic_bounded_on_unit_ball T b → analytic_bounded_on_unit_ball T' (fun z => z • eval_polynomial_family C.field (X z) (b z)) ∧
    ∃ Y, C.cone_fibration_structure ρ T' X (fun z => z • eval_polynomial_family C.field (X z) (b z)) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.nondegenerate_locus → Y t z ∈ C.nondegenerate_locus

def circle_average_bound_cone_bound_implication_chain : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (ρ T : ℝ), smooth_scale_invariant φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X c L V Y, C.orthonormal_frame_condition T X c L → analytic_bounded_on_unit_ball T V → C.cone_fibration_structure ρ T X V Y →
    CircleIntegrable (fun t => C.weighted_log_integral δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.weighted_log_integral δ φ (Y t)) 0 s ≤
      C.weighted_log_integral δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.submodule_x δ φ (X z) (V z)) 0 1 + η)

def functional_lower_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ), 0 ≤ δ → C.global_good_frame_hypothesis δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X c L B M v, C.orthonormal_frame_condition T X c L → C.bounded_orthonormal_frame T X B M → C.valid_params_structure x X →
    C.from_rows_cols_matrix_identities x v → (∀ Y, C.valid_params_structure x Y → C.modified_energy_functional δ φ ε Y ≤ C.modified_energy_functional δ φ ε X + θ) →
      -C.weighted_log_integral δ φ X - A * ε * (1 + winding_number_integral X) - η - v ≤ φ x

def disk_analytic_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (x : complex_vector_main_multivariable_approximation N) (D v : ℝ), 0 ≤ δ →
  C.global_good_frame_hypothesis δ φ → x ∈ C.nondegenerate_locus → C.toPair.derivative_bound x D → C.toPair.submeanish_property δ x → C.from_rows_cols_matrix_identities x v → -D - v ≤ φ x

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
