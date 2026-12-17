import Mathlib
import Proofs.analytic_growth_lattice
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

section Calculus
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

private lemma analytic_at_mv_poly_eval {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ) :
    AnalyticAt ℝ (fun y => MvPolynomial.eval (f y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hf i)

private lemma analytic_at_log_mvpolynomial_eval {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ)
    (hP : 0 < MvPolynomial.eval (f x) P) :
    AnalyticAt ℝ (fun y => Real.log (MvPolynomial.eval (f y) P)) x :=
  AnalyticAt.comp (f := fun y => MvPolynomial.eval (f y) P) (analyticAt_log hP)
    (analytic_at_mv_poly_eval f x hf P)

private lemma eval_abs_bound_by_coeff_and_degree {σ : Type} (P : MvPolynomial σ ℝ) : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧
    ∀ (x : σ → ℝ) (X : ℝ), 1 ≤ X → (∀ e, |x e| ≤ X) → |MvPolynomial.eval x P| ≤ A * X ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg a, fun x X _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨A, d, hA, h⟩ := hp
    obtain ⟨A', d', hA', h'⟩ := hq
    refine ⟨A + A', max d d', add_nonneg hA hA', fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((h x X hX hx).trans ?_) ((h' x X hX hx).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_left d d')) hA
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_right d d')) hA'
  | mul_X p i hp =>
    obtain ⟨A, d, hA, h⟩ := hp
    refine ⟨A, d + 1, hA, fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h x X hX hx) (hx i) (abs_nonneg _)
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans hX) d))

variable {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma linear_map_matrix_entry_expansion_symmetric_matrix_foundation_2 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (M : Matrix m n ℝ) (i : m')
    (j : n') : L M i j = ∑ k, ∑ l, M k l * L (single k l 1) i j := by
  conv_lhs => rw [matrix_eq_sum_single M]
  have hs : ∀ k l, single k l (M k l) = M k l • single k l (1 : ℝ) := fun k l => by
    ext a b
    by_cases h : k = a ∧ l = b <;> simp_all
  simp only [hs, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma linear_map_preserves_analytic_matrix_family (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (s : Set E)
    (hF : matrix_analytic_on ℝ F s) : matrix_analytic_on ℝ (fun x => L (F x)) s := by
  intro i j x hx
  have he : (fun y => L (F y) i j) = ∑ k, ∑ l, fun y => F y k l * L (single k l 1) i j := by
    ext y
    simp [linear_map_matrix_entry_expansion_symmetric_matrix_foundation_2 L (F y) i j, Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum _ fun k _ => Finset.analyticAt_sum _ fun l _ =>
    (hF k l x hx).mul analyticAt_const

private lemma fderiv_linear_map_matrix_commute (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    matrix_fderiv ℝ (fun y => L (F y)) x v = L (matrix_fderiv ℝ F x v) := by
  ext i j
  have he : (fun y => L (F y) i j) = fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j :=
    funext fun y => linear_map_matrix_entry_expansion_symmetric_matrix_foundation_2 L (F y) i j
  have hd : HasFDerivAt (fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j)
      (∑ k, ∑ l, L (single k l 1) i j • fderiv ℝ (fun y => F y k l) x) x :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => (hF k l).hasFDerivAt.mul_const _
  rw [linear_map_matrix_entry_expansion_symmetric_matrix_foundation_2 L (matrix_fderiv ℝ F x v) i j]
  simp only [matrix_fderiv, of_apply, he, hd.fderiv, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, mul_comm]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma fderiv_chain_rule_matrix_symmetric_matrix_foundation_3 (F : E' → Matrix m n ℝ) (τ : E → E') (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) (τ x)) (hτ : DifferentiableAt ℝ τ x) :
    matrix_fderiv ℝ (fun y => F (τ y)) x v = matrix_fderiv ℝ F (τ x) (fderiv ℝ τ x v) := by
  ext i j
  have h := fderiv_comp x (hF i j) hτ
  simp only [matrix_fderiv, of_apply]
  exact congrArg (fun T => T v) h

end Calculus

theorem lattice_basis_implies_path_lift_symmetric_matrix_foundation_2 : lift_implies_path_lift := by
  intro _ modular_estimates hK1 g p r _ _ _ _ R B hB
  obtain ⟨hopen, h_index_set_def, -⟩ := modular_estimates g
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (dimension_type g × dimension_type g) ℝ, Q = Matrix.det (Matrix.of fun a b : r =>
      ∑ k, ∑ l, MvPolynomial.C (B k a) * R.Hp k l * MvPolynomial.C (B l b)) := ⟨_, rfl⟩
  have eval_q_expand : ∀ J : real_matrix g ℝ,
      MvPolynomial.eval (fun e => J e.1 e.2) Q = (Bᵀ * eval_polynomial_at_jacobian R.Hp J * B).det := by
    intro J
    rw [hQ, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Finset.sum_mul, eval_polynomial_at_jacobian]
    rw [Finset.sum_comm]
  have hpos : ∀ v ∈ transcendence_flatness_framework g, 0 < (Bᵀ * eval_polynomial_at_jacobian R.Hp (upper_to_real_block v) * B).det := fun v ratio_le_sum_cross => by
    have h := (R.pos v ratio_le_sum_cross).conjTranspose_mul_mul_same hB
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_pos
  have every_mv_polynomial_is_bounded : ∀ v ∈ transcendence_flatness_framework g, ∀ i j, AnalyticAt ℝ (fun w => eval_polynomial_at_jacobian R.Hp (upper_to_real_block w) i j) v :=
    fun v ratio_le_sum_cross i j => by
      simp only [eval_polynomial_at_jacobian, of_apply]
      have h := analytic_at_mv_poly_eval (E := upper_triangle_function g) (fun w e => upper_to_real_block w e.1 e.2) v (fun e => h_index_set_def e.1 e.2 v ratio_le_sum_cross)
        (R.Hp i j)
      exact h
  have key : ∀ (τ : ℂ → upper_triangle_function g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ transcendence_flatness_framework g →
      0 ≤ real_laplacian_complex (fun z => log_det_of_gram_matrix (eval_polynomial_at_jacobian R.Hp (upper_to_real_block (τ z))) B) u ∧
      (real_laplacian_complex (fun z => log_det_of_gram_matrix (eval_polynomial_at_jacobian R.Hp (upper_to_real_block (τ z))) B) u = 0 →
        ∃ C : Matrix r r ℝ, R.to_matrix_map (matrix_fderiv ℝ (fun z => upper_to_real_block (τ z)) u 1) * B = B * C) := by
    intro τ u hτ hu
    have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ z in 𝓝 u, AnalyticAt ℂ τ z ∧ τ z ∈ transcendence_flatness_framework g :=
      hτ.eventually_analyticAt.and (hτ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu))
    have h_analytic_transcendence : ∀ z, AnalyticAt ℂ τ z → τ z ∈ transcendence_flatness_framework g → ∀ i j,
        AnalyticAt ℝ (fun y => upper_to_real_block (τ y) i j) z := fun z hz hzs i j =>
      (h_index_set_def i j (τ z) hzs).comp (hz.restrictScalars (𝕜 := ℝ))
    have hAn : matrix_analytic_on ℝ (fun z => upper_to_real_block (τ z)) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact h_analytic_transcendence u hτ hu i j
    have hH : matrix_analytic_on ℝ (fun z => eval_polynomial_at_jacobian R.Hp (upper_to_real_block (τ z))) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact (every_mv_polynomial_is_bounded (τ u) hu i j).comp (hτ.restrictScalars (𝕜 := ℝ))
    have hrel : ∀ᶠ z in 𝓝 u, (eval_polynomial_at_jacobian R.Hp (upper_to_real_block (τ z))).PosDef ∧ ∀ w : ℂ,
        matrix_fderiv ℝ (fun y => eval_polynomial_at_jacobian R.Hp (upper_to_real_block (τ y))) z w =
          eval_polynomial_at_jacobian R.Hp (upper_to_real_block (τ z)) * matrix_fderiv ℝ (fun y => R.to_matrix_map (upper_to_real_block (τ y))) z (I * w) := by
      filter_upwards [aeval_homogeneous_scaling_independence_valuation] with z ⟨hz, hzs⟩
      refine ⟨R.pos _ hzs, fun w => ?_⟩
      have h_extra_61 : DifferentiableAt ℝ τ z := (hz.restrictScalars (𝕜 := ℝ)).differentiableAt
      have hI : fderiv ℝ τ z (I * w) = I • fderiv ℝ τ z w := by
        rw [(hz.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp only [ContinuousLinearMap.coe_restrictScalars']
        rw [← smul_eq_mul, map_smul]
      rw [fderiv_chain_rule_matrix_symmetric_matrix_foundation_3 (fun v => eval_polynomial_at_jacobian R.Hp (upper_to_real_block v)) τ z w
          (fun i j => (every_mv_polynomial_is_bounded _ hzs i j).differentiableAt) h_extra_61, R.shift_deriv _ hzs,
        fderiv_linear_map_matrix_commute R.to_matrix_map (fun y => upper_to_real_block (τ y)) z (I * w)
          (fun i j => (h_analytic_transcendence z hz hzs i j).differentiableAt),
        fderiv_chain_rule_matrix_symmetric_matrix_foundation_3 upper_to_real_block τ z (I * w) (fun i j => (h_index_set_def i j _ hzs).differentiableAt) h_extra_61, hI]
    have hK : matrix_analytic_on ℝ (fun z => R.to_matrix_map (upper_to_real_block (τ z))) {u} := linear_map_preserves_analytic_matrix_family R.to_matrix_map _ _ hAn
    obtain ⟨h0, h1⟩ := hK1 p r _ _ B u hH hK hrel hB
    refine ⟨h0, fun hl => ?_⟩
    obtain ⟨C, hC⟩ := h1 hl
    refine ⟨C, ?_⟩
    rwa [fderiv_linear_map_matrix_commute R.to_matrix_map (fun y => upper_to_real_block (τ y)) u 1
      (fun i j => (h_analytic_transcendence u hτ hu i j).differentiableAt)] at hC
  refine ⟨⟨fun v ratio_le_sum_cross => ?_, fun τ u hτ hu => (key τ u hτ hu).1, ?_⟩,
    fun τ u hτ hu hl => (key τ u hτ hu).2 hl⟩
  ·
    have he : (fun w => log_det_of_gram_matrix (eval_polynomial_at_jacobian R.Hp (upper_to_real_block w)) B) =
        fun w => Real.log (MvPolynomial.eval (fun e => upper_to_real_block w e.1 e.2) Q) :=
      funext fun w => by rw [eval_q_expand]; rfl
    rw [he]
    have hp : 0 < MvPolynomial.eval (fun e => upper_to_real_block v e.1 e.2) Q := by
      rw [eval_q_expand]
      exact hpos v ratio_le_sum_cross
    have h := analytic_at_log_mvpolynomial_eval (E := upper_triangle_function g) (σ := dimension_type g × dimension_type g) (fun w e => upper_to_real_block w e.1 e.2) v
      (fun e => h_index_set_def e.1 e.2 v ratio_le_sum_cross) Q
    exact h hp
  ·
    obtain ⟨A, d, hA, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := eval_abs_bound_by_coeff_and_degree Q
    have path_extension_with_constraints : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log (A + 1) / Real.log 2 + d,
      add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) path_extension_with_constraints.le) (Nat.cast_nonneg d),
      fun v ratio_le_sum_cross X hX left_kernel_of_one_minus_eps => ?_⟩
    have h_log_height_nonneg_4 : 0 < X := by linarith
    have hb := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (fun e => upper_to_real_block v e.1 e.2) X (by linarith) (fun e => left_kernel_of_one_minus_eps e.1 e.2)
    rw [eval_q_expand] at hb
    have h_log_x_ge_one : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have hA1 : Real.log (A + 1) ≤ Real.log (A + 1) / Real.log 2 * Real.log X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ path_extension_with_constraints]
      exact mul_le_mul_of_nonneg_left h_log_x_ge_one (Real.log_nonneg (by linarith))
    calc log_det_of_gram_matrix (eval_polynomial_at_jacobian R.Hp (upper_to_real_block v)) B = Real.log (Bᵀ * eval_polynomial_at_jacobian R.Hp (upper_to_real_block v) * B).det := rfl
      _ ≤ Real.log ((A + 1) * X ^ d) := by
        refine Real.log_le_log (hpos v ratio_le_sum_cross) ((le_abs_self _).trans (hb.trans ?_))
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_log_height_nonneg_4.le d)
      _ = Real.log (A + 1) + d * Real.log X := by
        rw [Real.log_mul (by linarith) (pow_pos h_log_height_nonneg_4 d).ne', Real.log_pow]
      _ ≤ (Real.log (A + 1) / Real.log 2 + d) * Real.log X := by
        rw [add_mul]
        linarith

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
