import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.analytic_posdef_matrix_2

open matrix_constructions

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

private theorem mv_poly_analytic {ι : Type} {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i, AnalyticAt ℝ (g i) z)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℝ (fun t => MvPolynomial.eval (fun i => g i t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℂ => a) z)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hg i)

private theorem norm_sq_as_sum_star_mul (y : complex_vector_main_multivariable_approximation N) : ((squared_norm_sum_main_multivariable_approximation y : ℝ) : ℂ) = ∑ l, y l * star (y l) := by
  simp only [squared_norm_sum_main_multivariable_approximation, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem analytic_posdef_matrix {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.sos_certificate_condition δ φ e σ c) {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N}
    {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} (hX : C.bounded_orthonormal_frame T X B L)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1) :
    AnalyticOnNhd ℝ (conjugated_product_matrix σ c L X) (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (conjugated_product_matrix σ c L X z)).PosDef := by
  have h_analytic_at : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have h_analytic_on_ball : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have coeff_complex_height_bound : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h_analytic_at_3 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ).analyticAt _).comp (h_analytic_at z coeff_complex_height_bound)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → complex_vector_main_multivariable_approximation N) →L[ℂ] complex_vector_main_multivariable_approximation N).analyticAt _).comp
          (h_analytic_on_ball z coeff_complex_height_bound))).restrictScalars
    have h_analytic_at_2 : ∀ i a, AnalyticAt ℝ (fun t => nonvanishing_extension σ L X t i a) z := fun i a => by
      simp only [nonvanishing_extension, Matrix.of_apply, dotProduct]
      exact analytic_at_finset_sum _ fun l _ => (hLc _ l).fun_mul (mv_poly_analytic (g := fun m t => X t m) h_analytic_at_3 (σ i l))
    have analytic_at_squared_norm : AnalyticAt ℝ (fun t => ((squared_norm_sum_main_multivariable_approximation (X t) : ℝ) : ℂ)) z := by
      simp only [norm_sq_as_sum_star_mul]
      exact analytic_at_finset_sum _ fun l _ => (h_analytic_at_3 l).fun_mul (analytic_at_star (h_analytic_at_3 l))
    have kernel_nonzero : ((squared_norm_sum_main_multivariable_approximation (X z) : ℝ) : ℂ) ≠ 0 := by simp [h1 z hz]
    have existence_special_eigenvector : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((squared_norm_sum_main_multivariable_approximation (X t) : ℝ) : ℂ)) z := fun p =>
      ((h_analytic_at_3 p.1).fun_mul (analytic_at_star (h_analytic_at_3 p.2))).fun_div analytic_at_squared_norm kernel_nonzero
    have h_analytic_at_8 : ∀ i k, AnalyticAt ℝ (fun t => hermitian_matrix_from_polynomial c (X t) i k) z := by
      intro i k
      have h := mv_poly_analytic (g := fun p t => X t p.1 * star (X t p.2) / ((squared_norm_sum_main_multivariable_approximation (X t) : ℝ) : ℂ)) existence_special_eigenvector (c i k)
      beta_reduce at h
      unfold hermitian_matrix_from_polynomial
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [conjugated_product_matrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact analytic_at_finset_sum _ fun k _ =>
      (analytic_at_finset_sum _ fun i _ => (analytic_at_star (h_analytic_at_2 i a)).fun_mul (h_analytic_at_8 i k)).fun_mul (h_analytic_at_2 k b)
  · intro z hz
    have coeff_complex_height_bound : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hfr := hX.1 z coeff_complex_height_bound
    obtain ⟨_, h_deformation, hpos, _⟩ := hc.2 (X z) hfr.1.1 (h1 z hz)
    have hermitian_matrix_eq : hermitian_matrix_from_polynomial c (X z) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j) := by
      ext i j
      simp [hermitian_matrix_from_polynomial, h1 z hz]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ w : Fin n → ℂ, (nonvanishing_extension σ L X z).mulVec w = 0 → w = 0 := by
      intro w hw
      set ℓ : complex_vector_main_multivariable_approximation N := ∑ a, w a • L z a.succ with h_lift_sum
      have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (σ i l)) = 0 := by
        intro i
        have hi := congrFun hw i
        simp only [Matrix.mulVec, nonvanishing_extension, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [h_lift_sum, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul]
        rw [← hi]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [dotProduct]
        ring
      have h_span_range : ∀ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (σ i l)),
          ℓ ⬝ᵥ V = 0 := by
        intro V hV
        induction hV using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hℓ i
        | zero => simp
        | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
        | smul a x _ hx => simp [dotProduct_smul, hx]
      funext b
      have htan : C.busemann_retraction_structure (X z) (B z b) := by
        simpa using hfr.1.2.1 b.succ
      have h0 := h_span_range _ (h_deformation _ htan)
      rw [h_lift_sum, sum_dotProduct] at h0
      have h_matrix_identity_2 : ∀ a, L z a.succ ⬝ᵥ B z b = if a = b then 1 else 0 := by
        intro a
        simpa [Fin.succ_inj] using hfr.2 a.succ b.succ
      simp only [smul_dotProduct, h_matrix_identity_2, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      simpa using h0
    have hinj : Function.Injective (nonvanishing_extension σ L X z).mulVec := by
      intro w w' h
      have := house_zero_eq_zero_house_function_and_theta_polynomials (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
      exact sub_eq_zero.mp this
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (hermitian_matrix_eq ▸ hpos) hinj
    convert hP using 1
    ext a b
    rfl


end bounded_height_framework.main_multivariable_approximation.analytic_posdef_matrix_2
