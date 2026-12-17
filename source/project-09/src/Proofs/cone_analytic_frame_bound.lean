import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_frame_analytic_bound

open matrix_constructions Matrix

variable {N n : ℕ}

private theorem linear_combination_preserved {C : Cone N n} {y : complex_vector_main_multivariable_approximation N} {k : ℕ} {W : Fin k → complex_vector_main_multivariable_approximation N} (u : Fin k → ℂ)
    (hW : ∀ a, C.busemann_retraction_structure y (W a)) : C.busemann_retraction_structure y (∑ a, u a • W a) := by
  intro j
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, hW a j, smul_zero]

private theorem dot_product_matrix_transform (ξ : complex_vector_main_multivariable_approximation N) (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → complex_vector_main_multivariable_approximation N) (z : ℂ)
    (j : Fin n) : ξ ⬝ᵥ matrix_vector_apply_matrix_constructions U B z j = (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) j := by
  simp only [matrix_vector_apply_matrix_constructions, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rfl

private theorem star_dot_self_real_part {k : ℕ} (v : complex_vector_main_multivariable_approximation k) : (star v ⬝ᵥ v).re = squared_norm_sum_main_multivariable_approximation v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, squared_norm_sum_main_multivariable_approximation]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem linear_independent_matrix_transform_cone_frame_analytic_bound {y : complex_vector_main_multivariable_approximation N} {B : Fin n → complex_vector_main_multivariable_approximation N} {U : Matrix (Fin n) (Fin n) ℂ}
    (hB : LinearIndependent ℂ (Fin.cons y B : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) (hU : U.det ≠ 0) :
    LinearIndependent ℂ (Fin.cons y (fun j => ∑ a, U j a • B a) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
  rw [Fintype.linearIndependent_iff] at hB ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h := hB (Fin.cons (g 0) fun a => ∑ j, g j.succ * U j a)
    (by rw [Fin.sum_univ_succ]; simpa only [Fin.cons_zero, Fin.cons_succ] using hg)
  have h0 : g 0 = 0 := by simpa using h 0
  have boolean_component_weight : (fun j => g j.succ) ᵥ* U = 0 := by
    ext a
    simpa [Matrix.vecMul, dotProduct] using h a.succ
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hU boolean_component_weight
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun hz j

theorem analytic_bound_on_unit_ball (h_regularization : cone_regularization_property) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.sos_certificate_condition δ φ e σ c) {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N}
    {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} {U : ℂ → Fin n → Fin n → ℂ}
    (hX : C.bounded_orthonormal_frame T X B L) : (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1) → AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) →
      (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (conjugated_product_matrix σ c L X z)) →
    (∀ z ∈ closedBall (0 : ℂ) 1, C.matrix_submodule_retraction (X z) (Fin.cons (X z) (matrix_vector_apply_matrix_constructions U B z))) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.submodule_x δ φ (X z) (matrix_vector_apply_matrix_constructions U B z j) ≤ n ∧
        Real.exp (-φ (X z)) ≤ inner_product_of_up_maps_formula (Fin.cons (X z) (matrix_vector_apply_matrix_constructions U B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
  intro h1 _ det_bound_divisibility split_witness
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1, C.matrix_submodule_retraction (X z) (Fin.cons (X z) (matrix_vector_apply_matrix_constructions U B z)) := by
    intro z hz
    obtain ⟨⟨h_cone_admissibility, htan, hind⟩, _⟩ := hX.1 z hz
    refine ⟨h_cone_admissibility, fun a => ?_, linear_independent_matrix_transform_cone_frame_analytic_bound hind (det_bound_divisibility z hz)⟩
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using htan 0
    · simp only [Fin.cons_succ, matrix_vector_apply_matrix_constructions]
      exact linear_combination_preserved _ fun b => by simpa using htan b.succ
  refine ⟨hframe, fun z hz => ?_⟩
  have coeff_complex_height_bound : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨⟨h_cone_admissibility, htan, hind⟩, h_matrix_identity_2⟩ := hX.1 z coeff_complex_height_bound
  obtain ⟨w_cover_result, -, -, h_analytic_at_8⟩ := hc.2 (X z) h_cone_admissibility (h1 z hz)
  apply h_analytic_at_8 _ (hframe z coeff_complex_height_bound)
  intro ξ hξ
  have h_deformation := ((h_regularization N n C.toCone).2.2 (X z) h_cone_admissibility).2.2.1 _ ⟨h_cone_admissibility, htan, hind⟩
  have hσ : ∀ i, (ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (nonvanishing_extension σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a) i := by
    intro i
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_deformation _ (w_cover_result i))
    have g_in_closure : ∀ a, (L z a ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) = g a := by
      intro a
      rw [← hg, dotProduct_sum]
      simp only [dotProduct_smul, h_matrix_identity_2, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [Matrix.mulVec, nonvanishing_extension, Matrix.of_apply, g_in_closure]
    rw [← hg, dotProduct_sum, Fin.sum_univ_succ]
    simp only [dotProduct_smul, Fin.cons_zero, Fin.cons_succ, hξ, smul_eq_mul, mul_zero, zero_add]
    rfl
  have hw : (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      nonvanishing_extension σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a := funext hσ
  have h_matrix_eval_eq : (Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j)) =
      hermitian_matrix_from_polynomial c (X z) := by
    ext i j
    simp [hermitian_matrix_from_polynomial, h1 z hz]
  have hH : Matrix.of (conjugated_product_matrix σ c L X z) =
      (nonvanishing_extension σ L X z).conjTranspose * hermitian_matrix_from_polynomial c (X z) * nonvanishing_extension σ L X z := by
    ext a b
    rfl
  have key : squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ matrix_vector_apply_matrix_constructions U B z j) = squared_norm_sum_main_multivariable_approximation (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) := by
    congr 1
    funext j
    exact dot_product_matrix_transform ξ U B z j
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (Mᴴ * M) *ᵥ v := by
    intro M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have e2 : ∀ (s : Matrix (Fin R) (Fin n) ℂ) (M : Matrix (Fin R) (Fin R) ℂ) (v : Fin n → ℂ),
      star (s *ᵥ v) ⬝ᵥ (M *ᵥ (s *ᵥ v)) = star v ⬝ᵥ (sᴴ * M * s) *ᵥ v := by
    intro s M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hw, h_matrix_eval_eq, key, product_upper_set, ← star_dot_self_real_part, e1, e2, split_witness z hz, hH]


end bounded_height_framework.main_multivariable_approximation.cone_frame_analytic_bound
