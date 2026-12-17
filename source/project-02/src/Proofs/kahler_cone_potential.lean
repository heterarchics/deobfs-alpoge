import Proofs.multivariable_approximation

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

def eval_polynomial_family {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : lifting_data_valuation_ring_axioms N) (c : lifting_data_valuation_ring_axioms R) : lifting_data_valuation_ring_axioms P :=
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
  step_bound_transfer : ∀ i l, ∃ A : Fin s → MvPolynomial (Fin N) ℂ, ∀ y ∈ toCone.adjoin_element_of_sequence,
    MvPolynomial.eval y (∑ j, field i j * MvPolynomial.pderiv j (iterated_boundary_list l)) = MvPolynomial.eval y (∑ l', A l' * iterated_boundary_list l')
  fibre : ∀ y ∈ toCone.adjoin_element_of_sequence, (∀ c, toCone.busemann_retraction_structure y (eval_polynomial_family field y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (value i a)).rank = n + 1 ∧
    (∀ c, eval_polynomial_family value y c = 0 → eval_polynomial_family field y c = 0) ∧
    (∃ c, eval_polynomial_family field y c = y ∧ eval_polynomial_family value y c = fun a => MvPolynomial.eval y (euler a)) ∧
    ((∀ V, toCone.busemann_retraction_structure y V → ∃ c, eval_polynomial_family field y c = V) ↔ ∃ l, MvPolynomial.eval y (iterated_boundary_list l) ≠ 0)

namespace Pair
variable (C : Pair N n)

def delta_image_ideal : Set (lifting_data_valuation_ring_axioms N) := {y ∈ C.adjoin_element_of_sequence | ∃ l, MvPolynomial.eval y (C.iterated_boundary_list l) ≠ 0}

def specialization_set (y : lifting_data_valuation_ring_axioms N) (c : Fin n → lifting_data_valuation_ring_axioms C.R) : Fin (n + 1) → lifting_data_valuation_ring_axioms C.P :=
  Fin.cons (fun a => MvPolynomial.eval y (C.euler a)) fun j => eval_polynomial_family C.value y (c j)

def dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (y : lifting_data_valuation_ring_axioms N) (c : Fin n → lifting_data_valuation_ring_axioms C.R) : Prop := y ∈ C.adjoin_element_of_sequence ∧ LinearIndependent ℂ (C.specialization_set y c)

def weighted_log_potential (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ) (y : lifting_data_valuation_ring_axioms N) (c : Fin n → lifting_data_valuation_ring_axioms C.R) : ℝ :=
  (1 + δ) * Real.log (vandermonde_moment_matrix (C.specialization_set y c)) - ((n + 1) * (C.k + 1) - δ) * Real.log (squared_norm_sum_main_multivariable_approximation y) + φ y

def valuation_subring_condition_Frame (K : lifting_data_valuation_ring_axioms N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.adjoin_element_of_sequence ∧
  (∀ y ∈ C.adjoin_element_of_sequence, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ a : ℂ, a ≠ 0 → K y = (‖a‖ ^ 2 : ℝ) • K (a • y)) ∧
  ∀ (X : ℂ → lifting_data_valuation_ring_axioms N) (c : ℂ → Fin n → lifting_data_valuation_ring_axioms C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X t) (c t)) →
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (vandermonde_moment_matrix (C.specialization_set (X t) (c t)))) z 1 = quadratic_poly_def (Matrix.of (K (X z))) (deriv X z)

def local_chart_compatibility (X : ℂ → lifting_data_valuation_ring_axioms N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.delta_image_ideal

def derivative_bound (x : lifting_data_valuation_ring_axioms N) (D : ℝ) : Prop := ∀ X, C.local_chart_compatibility X → X 0 = x → normalized_schur_complement x (deriv X 0) ≤ D

def submeanish_property (δ : ℝ) (x : lifting_data_valuation_ring_axioms N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → lifting_data_valuation_ring_axioms N) (c : ℂ → Fin n → lifting_data_valuation_ring_axioms C.R),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ c (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X z) (c z)) →
    C.weighted_log_potential δ 0 x (c 0) - A ≤ Real.circleAverage (fun z => C.weighted_log_potential δ 0 (X z) (c z)) 0 1

def orthonormal_frame_condition (T : ℝ) (X : ℂ → lifting_data_valuation_ring_axioms N) (c : ℂ → Fin n → lifting_data_valuation_ring_axioms C.R) (L : ℂ → Fin (n + 1) → lifting_data_valuation_ring_axioms C.P) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.adjoin_element_of_sequence ∧ ∀ a b, L z a ⬝ᵥ C.specialization_set (X z) (c z) b = if a = b then 1 else 0) ∧
    analytic_bounded_on_unit_ball T X ∧ analytic_bounded_on_unit_ball T c ∧ analytic_bounded_on_unit_ball T L

def degree_subtract_image_bound (x : lifting_data_valuation_ring_axioms N) (A : ℝ) : Prop := ∀ c : Fin n → lifting_data_valuation_ring_axioms C.R, vandermonde_moment_matrix (C.specialization_set x c) ≤
  Real.exp A * squared_norm_sum_main_multivariable_approximation x ^ ((n + 1) * C.k) * vandermonde_moment_matrix (Fin.cons x fun j => eval_polynomial_family C.field x (c j) : Fin (n + 1) → lifting_data_valuation_ring_axioms N)

end Pair

structure kahler_pair (N n : ℕ) extends Pair N n where
  val_ev_dominated_by_const : lifting_data_valuation_ring_axioms N → Fin N → Fin N → ℂ
  valuation_membership_property_perturbed_var_map_bounds : toPair.valuation_subring_condition_Frame val_ev_dominated_by_const

namespace kahler_pair
variable (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ)

def submodule_2 (y V : lifting_data_valuation_ring_axioms N) : ℝ :=
  (1 + δ) * quadratic_poly_def (Matrix.of (C.val_ev_dominated_by_const y)) V - ((n + 1) * (C.k + 1) - δ) * normalized_schur_complement y V + complex_hessian_quadratic_form_main_multivariable_approximation φ y V

def good_frame_exists (y : lifting_data_valuation_ring_axioms N) : Prop := ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 y c ∧ ∑ j, C.submodule_2 δ φ y (eval_polynomial_family C.field y (c j)) < n ∧
  Real.exp (-φ y) * squared_norm_sum_main_multivariable_approximation y ^ ((n + 1) * (C.k + 1)) < vandermonde_moment_matrix (C.specialization_set y c)

def global_good_frame_hypothesis : Prop := smooth_scale_invariant φ ∧ ∀ y ∈ C.adjoin_element_of_sequence, C.good_frame_exists δ φ y

def infimum_of_admissible_values (y : lifting_data_valuation_ring_axioms N) : ℝ := sInf {a | ∃ ψ, C.global_good_frame_hypothesis δ ψ ∧ ψ y = a}

def weighted_log_integral (X : ℂ → lifting_data_valuation_ring_axioms N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.submodule_2 δ φ (X z) (deriv X z)

def modified_energy_functional (ε : ℝ) (X : ℂ → lifting_data_valuation_ring_axioms N) : ℝ := normalized_schur_complement (X 0) (deriv X 0) - C.weighted_log_integral δ φ X - ε * winding_number_integral X

def pos_def_separated_adjoint_bounded (x : lifting_data_valuation_ring_axioms N) (X : ℂ → lifting_data_valuation_ring_axioms N) : Prop := C.toPair.local_chart_compatibility X ∧ (∃ a : ℂ, X 0 = a • x) ∧
  IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball 0 1)

def minimizer_condition (ε : ℝ) (x : lifting_data_valuation_ring_axioms N) (X : ℂ → lifting_data_valuation_ring_axioms N) : Prop :=
  C.pos_def_separated_adjoint_bounded x X ∧ ∀ Y, C.pos_def_separated_adjoint_bounded x Y → C.modified_energy_functional δ φ ε Y ≤ C.modified_energy_functional δ φ ε X

def sos_certificate_condition (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) : Prop := ∀ y ∈ C.adjoin_element_of_sequence, squared_norm_sum_main_multivariable_approximation y = 1 →
  (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j)).PosDef ∧ ∀ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 y c →
    (∀ ξ : lifting_data_valuation_ring_axioms C.P, (ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.euler a)) = 0 → squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ eval_polynomial_family C.value y (c j)) =
      quadratic_poly_def (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j))
        fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.value i a)) →
    ∑ j, C.submodule_2 δ φ y (eval_polynomial_family C.field y (c j)) ≤ n ∧ Real.exp (-φ y) ≤ vandermonde_moment_matrix (C.specialization_set y c)

end kahler_pair

def regularity_conditions : Prop := ∀ (N n : ℕ) (C : Pair N n), ∀ y ∈ C.adjoin_element_of_sequence, (∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 y c) ∧
  (∀ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 y c → (∀ b, ∃ (a₀ : ℂ) (a : Fin n → ℂ), eval_polynomial_family C.value y b = a₀ • C.specialization_set y c 0 +
      ∑ j, a j • eval_polynomial_family C.value y (c j) ∧ eval_polynomial_family C.field y b = a₀ • y + ∑ j, a j • eval_polynomial_family C.field y (c j)) ∧
    (y ∈ C.delta_image_ideal ↔ C.base_change_fiber_data y (Fin.cons y fun j => eval_polynomial_family C.field y (c j)))) ∧
  (y ∈ C.delta_image_ideal → (∀ a : ℂ, a ≠ 0 → a • y ∈ C.delta_image_ideal) ∧ ∃ A, ∀ᶠ x in 𝓝[C.adjoin_element_of_sequence] y, C.degree_subtract_image_bound x A) ∧
  ∀ (χ : lifting_data_valuation_ring_axioms n → lifting_data_valuation_ring_axioms N) (t₀ : lifting_data_valuation_ring_axioms n), AnalyticAt ℂ χ t₀ → χ t₀ = y → y ∈ C.delta_image_ideal →
    (∀ᶠ t in 𝓝 t₀, C.base_change_fiber_data (χ t) (analytic_jacobian_extension χ t)) → ∃ c : lifting_data_valuation_ring_axioms n → Fin n → lifting_data_valuation_ring_axioms C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (χ t) (c t) ∧ ∀ j, eval_polynomial_family C.field (χ t) (c t j) = fderiv ℂ χ t (standard_basis_vector_main_multivariable_approximation j)

def gauss_norm : Prop := ∀ (N n : ℕ) (C : Pair N n), ∃ K, C.valuation_subring_condition_Frame K

def bundled_prop_structure_with_evaluation_and_reduction : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), smooth_scale_invariant φ →
  (∃ H : lifting_data_valuation_ring_axioms N → Fin N → Fin N → ℂ, ContinuousOn H C.adjoin_element_of_sequence ∧ ∀ y ∈ C.adjoin_element_of_sequence, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.submodule_2 δ φ y V = quadratic_poly_def (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.adjoin_element_of_sequence, |φ y| ≤ b ∧ ∀ V, |C.submodule_2 δ φ y V| ≤ b * normalized_schur_complement y V ∧ |complex_hessian_quadratic_form_main_multivariable_approximation φ y V| ≤ b * normalized_schur_complement y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.submodule_2 δ φ (c • y) (c • V + a • y) = C.submodule_2 δ φ y V) ∧
  (∀ (X : ℂ → lifting_data_valuation_ring_axioms N) (c : ℂ → Fin n → lifting_data_valuation_ring_axioms C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X t) (c t)) → ContDiffAt ℝ 2 (fun t => C.weighted_log_potential δ φ (X t) (c t)) z ∧
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => C.weighted_log_potential δ φ (X t) (c t)) z 1 = C.submodule_2 δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → lifting_data_valuation_ring_axioms N) (c : ℂ → Fin n → lifting_data_valuation_ring_axioms C.R), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ c (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X z) (c z)) → C.weighted_log_integral δ φ X =
      Real.circleAverage (fun z => C.weighted_log_potential δ φ (X z) (c z)) 0 1 - C.weighted_log_potential δ φ (X 0) (c 0)

def scaling_log_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), smooth_scale_invariant φ → ∃ b, ∀ x X,
  C.pos_def_separated_adjoint_bounded x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.pos_def_separated_adjoint_bounded x (fun z => X (r * z)) ∧
    winding_number_integral (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) ∧
    |C.weighted_log_integral δ φ X - C.weighted_log_integral δ φ fun z => X (r * z)| ≤ b * winding_number_integral X * (-Real.log r)

def scaling_limit_existence : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℂ → lifting_data_valuation_ring_axioms N), finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.adjoin_element_of_sequence) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c L, C.orthonormal_frame_condition T (fun z => X (r * z)) c L

def limit_closure_of_admissible : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℕ → ℂ → lifting_data_valuation_ring_axioms N) (Y : ℂ → lifting_data_valuation_ring_axioms N), (∀ i, C.local_chart_compatibility (X i)) →
  TendstoLocallyUniformlyOn X Y atTop (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0) → Y 0 ∈ C.delta_image_ideal → C.local_chart_compatibility Y

def cone_approximation_existence : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ) (x : lifting_data_valuation_ring_axioms N) (D : ℝ), smooth_scale_invariant φ →
  x ∈ C.delta_image_ideal → C.toPair.derivative_bound x D → C.toPair.submeanish_property δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.minimizer_condition δ φ ε x X ∧
    ε * (1 + winding_number_integral X) ≤ η ∧ C.weighted_log_integral δ φ X ≤ D

def analytic_extension_into_cone : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ) (x : lifting_data_valuation_ring_axioms N) (ε : ℝ) (X : ℂ → lifting_data_valuation_ring_axioms N),
  smooth_scale_invariant φ → 0 < ε → C.minimizer_condition δ φ ε x X →
    ∃ Y, finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.adjoin_element_of_sequence

def exponential_twist_preservation : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ T', ∀ X c L (η : ℂ → ℂ) B M B' M', C.orthonormal_frame_condition T X c L →
  AnalyticOnNhd ℂ η (closedBall 0 1) → C.bounded_orthonormal_frame T X B M → C.bounded_orthonormal_frame T (fun z => exp (η z) • X z) B' M' →
    ∃ L', C.orthonormal_frame_condition T' (fun z => exp (η z) • X z) c L'

def construction_data_structure_matrix_quadratic_forms : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), C.global_good_frame_hypothesis δ φ →
  ∃ h, C.sos_certificate_condition δ φ h

def uniform_integral_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), C.global_good_frame_hypothesis δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X c L, C.orthonormal_frame_condition T X c L → (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1) → ∃ b : ℂ → Fin n → lifting_data_valuation_ring_axioms C.R, analytic_bounded_on_unit_ball T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X z) (b z)) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.submodule_2 δ φ (X z) (eval_polynomial_family C.field (X z) (b z j)) ≤ n ∧
      ∑ j, normalized_schur_complement (X z) (eval_polynomial_family C.field (X z) (b z j)) ≤ A ∧ Real.exp (-φ (X z)) ≤ vandermonde_moment_matrix (C.specialization_set (X z) (b z))) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X t) (t • eval_polynomial_family C.field (X t) (b t j))) z 1 ≤ A * (1 + winding_number_integral X)

def local_extension_map : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ E : lifting_data_valuation_ring_axioms N × lifting_data_valuation_ring_axioms C.R → lifting_data_valuation_ring_axioms N, ∀ y, ‖y‖ ≤ T →
  E (y, 0) = y ∧ (∀ c, fderiv ℂ E (y, 0) (0, c) = eval_polynomial_family C.field y c) ∧ ∀ c ∈ closedBall (0 : lifting_data_valuation_ring_axioms C.R) ρ,
    AnalyticAt ℂ E (y, c) ∧ (y ∈ C.adjoin_element_of_sequence → E (y, c) ∈ insert 0 C.adjoin_element_of_sequence) ∧ (y ∈ C.delta_image_ideal → E (y, c) ∈ insert 0 C.delta_image_ideal)

def fiberwise_deformation : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X c L (b : ℂ → lifting_data_valuation_ring_axioms C.R),
  C.orthonormal_frame_condition T X c L → analytic_bounded_on_unit_ball T b → analytic_bounded_on_unit_ball T' (fun z => z • eval_polynomial_family C.field (X z) (b z)) ∧
    ∃ Y, C.second_order_expansion ρ T' X (fun z => z • eval_polynomial_family C.field (X z) (b z)) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.delta_image_ideal → Y t z ∈ C.delta_image_ideal

def circle_average_bound_cone_bound_implication_chain : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ) (ρ T : ℝ), smooth_scale_invariant φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X c L V Y, C.orthonormal_frame_condition T X c L → analytic_bounded_on_unit_ball T V → C.second_order_expansion ρ T X V Y →
    CircleIntegrable (fun t => C.weighted_log_integral δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.weighted_log_integral δ φ (Y t)) 0 s ≤
      C.weighted_log_integral δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.submodule_2 δ φ (X z) (V z)) 0 1 + η)

def functional_lower_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ), 0 ≤ δ → C.global_good_frame_hypothesis δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X c L B M v, C.orthonormal_frame_condition T X c L → C.bounded_orthonormal_frame T X B M → C.pos_def_separated_adjoint_bounded x X →
    C.degree_subtract_image_bound x v → (∀ Y, C.pos_def_separated_adjoint_bounded x Y → C.modified_energy_functional δ φ ε Y ≤ C.modified_energy_functional δ φ ε X + θ) →
      -C.weighted_log_integral δ φ X - A * ε * (1 + winding_number_integral X) - η - v ≤ φ x

def pointwise_functional_bound : Prop := ∀ (N n : ℕ) (C : kahler_pair N n) (δ : ℝ) (φ : lifting_data_valuation_ring_axioms N → ℝ) (x : lifting_data_valuation_ring_axioms N) (D v : ℝ), 0 ≤ δ →
  C.global_good_frame_hypothesis δ φ → x ∈ C.delta_image_ideal → C.toPair.derivative_bound x D → C.toPair.submeanish_property δ x → C.degree_subtract_image_bound x v → -D - v ≤ φ x

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
