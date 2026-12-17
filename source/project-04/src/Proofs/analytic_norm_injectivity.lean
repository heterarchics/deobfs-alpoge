import Proofs.jacobian_gram_matrix
import Proofs.sphere_norm_matrix_eval

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.analytic_norm_sq_properties

open bounded_height_framework.main_multivariable_approximation.matrix_constructions (hermitian_matrix_from_polynomial)
open bounded_height_framework.main_multivariable_approximation.sphere_matrix_eval_smoothness bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.jacobian_and_gram_matrices

variable {N n : ℕ}

private theorem analytic_at_star {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => star (f t)) z := by
  have h := (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf
  convert h using 1
  funext t
  simp

private theorem analytic_at_finset_sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) z) : AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z := by
  have h := Finset.analyticAt_sum s hf
  simpa [Finset.sum_fn] using h

private theorem analytic_at_mv_poly_eval {ι : Type} {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i, AnalyticAt ℝ (g i) z)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℝ (fun t => MvPolynomial.eval (fun i => g i t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℂ => a) z)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hg i)

private theorem norm_sq_as_sum_star_mul (y : complex_vector_main_multivariable_approximation N) : ((squared_norm_sum_main_multivariable_approximation y : ℝ) : ℂ) = ∑ l, y l * star (y l) := by
  simp only [squared_norm_sum_main_multivariable_approximation, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem norm_sq_smul_norm_sq_properties_and_scaling (a : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (a • y) = ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem norm_sq_normalize {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ squared_norm_sum_main_multivariable_approximation (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := norm_pos_on_sphere hy
  refine ⟨Real.sqrt (squared_norm_sum_main_multivariable_approximation y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [norm_sq_smul_norm_sq_properties_and_scaling, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem mul_vec_injective_on_ball {C : Pair N n} {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Function.Injective (pad_with_one C.value L X z).mulVec := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ w : Fin n → ℂ, (pad_with_one C.value L X z).mulVec w = 0 → w = 0 := by
    intro w hw
    set ℓ : complex_vector_main_multivariable_approximation C.P := ∑ a, w a • L z a.succ with h_lift_sum
    have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (C.value i l)) = 0 := by
      intro i
      have hi := congrFun hw i
      simp only [Matrix.mulVec, pad_with_one, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      rw [h_lift_sum, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
      rw [← hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dotProduct]
      ring
    funext b
    have derivation_comb_zero : ℓ ⬝ᵥ eval_polynomial_family C.value (X z) (c z b) = 0 := by
      simp only [eval_polynomial_family, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hℓ i
      simp only [dotProduct] at this
      calc ∑ l, ℓ l * (c z b i * MvPolynomial.eval (X z) (C.value i l))
          = c z b i * ∑ l, ℓ l * MvPolynomial.eval (X z) (C.value i l) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have h_matrix_identity_2 : ∀ a, L z a.succ ⬝ᵥ eval_polynomial_family C.value (X z) (c z b) = if a = b then 1 else 0 := by
      intro a
      have h := (hX.1 z hz).2 a.succ b.succ
      simpa [Pair.weierstrass_triple, Fin.succ_inj] using h
    rw [h_lift_sum, sum_dotProduct] at derivation_comb_zero
    simp only [smul_dotProduct, h_matrix_identity_2, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at derivation_comb_zero
    simpa using derivation_comb_zero
  intro w w' h
  have := house_zero_eq_zero_house_function_and_theta_polynomials (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem analytic_on_sphere_pos_def (h_regularization : cone_regularization_property) {C : kahler_pair N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.sos_certificate_condition δ φ h) {T : ℝ}
    {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L) :
    AnalyticOnNhd ℝ (gram_matrix_from_jacobian C.value h L X) (sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (gram_matrix_from_jacobian C.value h L X z)).PosDef := by
  have h_analytic_at_2 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have h_analytic_on_ball : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have coeff_complex_height_bound : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h_analytic_at_4 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ).analyticAt _).comp (h_analytic_at_2 z coeff_complex_height_bound)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : complex_vector_main_multivariable_approximation C.P →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → complex_vector_main_multivariable_approximation C.P) →L[ℂ] complex_vector_main_multivariable_approximation C.P).analyticAt _).comp
          (h_analytic_on_ball z coeff_complex_height_bound))).restrictScalars
    have h_analytic_at_3 : ∀ i a, AnalyticAt ℝ (fun t => pad_with_one C.value L X t i a) z := fun i a => by
      simp only [pad_with_one, Matrix.of_apply, dotProduct]
      exact analytic_at_finset_sum _ fun l _ =>
        (hLc _ l).fun_mul (analytic_at_mv_poly_eval (g := fun m t => X t m) h_analytic_at_4 (C.value i l))
    have analytic_at_squared_norm : AnalyticAt ℝ (fun t => ((squared_norm_sum_main_multivariable_approximation (X t) : ℝ) : ℂ)) z := by
      simp only [norm_sq_as_sum_star_mul]
      exact analytic_at_finset_sum _ fun l _ => (h_analytic_at_4 l).fun_mul (analytic_at_star (h_analytic_at_4 l))
    have kernel_nonzero : ((squared_norm_sum_main_multivariable_approximation (X z) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_on_sphere (hX.1 z coeff_complex_height_bound).1.1).ne'
    have existence_special_eigenvector : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((squared_norm_sum_main_multivariable_approximation (X t) : ℝ) : ℂ)) z := fun p =>
      ((h_analytic_at_4 p.1).fun_mul (analytic_at_star (h_analytic_at_4 p.2))).fun_div analytic_at_squared_norm kernel_nonzero
    have h_analytic_at_10 : ∀ i k, AnalyticAt ℝ (fun t => hermitian_matrix_from_polynomial h (X t) i k) z := by
      intro i k
      have h := analytic_at_mv_poly_eval (g := fun p t => X t p.1 * star (X t p.2) / ((squared_norm_sum_main_multivariable_approximation (X t) : ℝ) : ℂ)) existence_special_eigenvector (h i k)
      beta_reduce at h
      unfold hermitian_matrix_from_polynomial
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [gram_matrix_from_jacobian, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact analytic_at_finset_sum _ fun k _ =>
      (analytic_at_finset_sum _ fun i _ => (analytic_at_star (h_analytic_at_3 i a)).fun_mul (h_analytic_at_10 i k)).fun_mul (h_analytic_at_3 k b)
  · intro z hz
    have hy : X z ∈ C.cone_set := (hX.1 z hz).1
    obtain ⟨r, hr, norm_sq_eq_4⟩ := norm_sq_normalize hy.1
    have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
    have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.cone_set := (((h_regularization N n C.toCone).2.2 _ hy).1 _ hr0).1
    have hpos := (hc _ hu norm_sq_eq_4).1
    have hermitian_matrix_eq : hermitian_matrix_from_polynomial h (X z) = Matrix.of fun i j =>
        MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (h i j) := by
      rw [← matrix_eval_scale_invariant h hr0 (X z), matrix_eval_unit_norm_formula h norm_sq_eq_4]
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (hermitian_matrix_eq ▸ hpos) (mul_vec_injective_on_ball hX hz)
    convert hP using 1
    ext a b
    rfl

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.analytic_norm_sq_properties
