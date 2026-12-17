import Proofs.product_manifold_charts
import Proofs.complex_differentiability_criterion
import Proofs.compact_quadratic_smooth_lift
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace wirtinger_coefficients
variable {n : ℕ}

theorem F_b_relation {θ : E n → Fin n → ℂ} {τ : E n → E n} {y : E n} (hτ : ContDiffAt ℝ ∞ τ y) (hθ : ContDiffAt ℝ ∞ θ (τ y))
    (j : Fin n) (v : E n) : fderiv ℝ (fun z => (θ (τ z) ᵥ* to_matrix (fderiv ℝ τ z)) j) y v =
      ∑ i, (θ (τ y) i * fderiv ℝ (fderiv ℝ τ) y v (Pi.single j 1) i +
        fderiv ℝ τ y (Pi.single j 1) i * fderiv ℝ (fun z => θ z i) (τ y) (fderiv ℝ τ y v)) := by
  have h1 : HasFDerivAt τ (fderiv ℝ τ y) y := (hτ.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ i, HasFDerivAt (fun z => θ (τ z) i) (fderiv ℝ (fun z => θ z i) (τ y) ∘L fderiv ℝ τ y) y := fun i =>
    HasFDerivAt.comp y (g := fun z => θ z i) ((contDiffAt_pi.1 hθ i).differentiableAt (by simp)).hasFDerivAt h1
  have h4 : ∀ i, HasFDerivAt (fun z => fderiv ℝ τ z (Pi.single j 1) i)
      ((eval_composed_with_w_is_zero i ∘L ContinuousLinearMap.apply ℝ (E n) (Pi.single j 1 : E n)) ∘L fderiv ℝ (fderiv ℝ τ) y) y := fun i =>
    (eval_composed_with_w_is_zero i ∘L ContinuousLinearMap.apply ℝ (E n) (Pi.single j 1 : E n)).hasFDerivAt.comp y h2
  have h5 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h3 i).mul (h4 i)
  have e : fderiv ℝ (fun z => (θ (τ z) ᵥ* to_matrix (fderiv ℝ τ z)) j) y = _ := h5.fderiv
  rw [e, ContinuousLinearMap.sum_apply]
  rfl

theorem second_fderiv_complex_linear {τ : E n → E n} {y : E n} (hτ : ContDiffAt ℝ ∞ τ y) (h : eventually_differentiable τ y) (v w : E n) :
    fderiv ℝ (fderiv ℝ τ) y (I • w) v = I • fderiv ℝ (fderiv ℝ τ) y w v := by
  have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have s := (hτ.isSymmSndFDerivAt (by simp)).eq
  rw [s (I • w) v, s w v]
  have a : HasFDerivAt (fun z => fderiv ℝ τ z (I • w)) _ y :=
    (ContinuousLinearMap.apply ℝ (E n) (I • w)).hasFDerivAt.comp y h2
  have b : HasFDerivAt (fun z => I • fderiv ℝ τ z w) _ y :=
    ((ContinuousLinearMap.apply ℝ (E n) w).hasFDerivAt.comp y h2).const_smul I
  have e : (fun z => fderiv ℝ τ z (I • w)) =ᶠ[𝓝 y] fun z => I • fderiv ℝ τ z w :=
    Eventually.mono (p := fun t => DifferentiableAt ℂ τ t) h fun z hz => inverse_sq_list.linear_map_preserves_reduction hz w
  exact congrArg (· v) (a.unique (b.congr_of_eventuallyEq e))

theorem fderiv_real_decomposition (φ : E n → ℂ) (y w : E n) :
    fderiv ℝ φ y w = ∑ k, (primrec_list_int_get k φ y * w k + power_basis_from_adjoin k φ y * starRingEnd ℂ (w k)) := by
  rw [no_good_approximation_exists.main_result_6_2, ContinuousLinearMap.sum_apply]
  rfl

theorem computable_binary_composition_computable_function_closure_5 {φ : E n → ℂ} {y : E n} {k : Fin n} {a b : ℂ} (h1 : fderiv ℝ φ y (Pi.single k 1) = a + b)
    (h2 : fderiv ℝ φ y (Pi.single k I) = I * a - I * b) : power_basis_from_adjoin k φ y = b ∧ primrec_list_int_get k φ y = a := by
  rw [power_basis_from_adjoin, primrec_list_int_get, h1, h2]
  simp only [smul_eq_mul]
  constructor
  · linear_combination ((a - b) / 2) * I_mul_I
  · linear_combination (-(a - b) / 2) * I_mul_I

theorem both {θ : E n → Fin n → ℂ} {τ : E n → E n} {y : E n} (hτ : ContDiffAt ℝ ∞ τ y) (h : eventually_differentiable τ y)
    (hθ : ContDiffAt ℝ ∞ θ (τ y)) (j k : Fin n) :
    power_basis_from_adjoin k (fun z => (θ (τ z) ᵥ* to_matrix (fderiv ℝ τ z)) j) y = (∑ i, ∑ l, fderiv ℝ τ y (Pi.single j 1) i *
      power_basis_from_adjoin l (fun z => θ z i) (τ y) * starRingEnd ℂ (fderiv ℝ τ y (Pi.single k 1) l)) ∧
    primrec_list_int_get k (fun z => (θ (τ z) ᵥ* to_matrix (fderiv ℝ τ z)) j) y =
      ∑ i, θ (τ y) i * fderiv ℝ (fderiv ℝ τ) y (Pi.single k 1) (Pi.single j 1) i + ∑ i, ∑ l,
        fderiv ℝ τ y (Pi.single j 1) i * primrec_list_int_get l (fun z => θ z i) (τ y) * fderiv ℝ τ y (Pi.single k 1) l := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have d : DifferentiableAt ℂ τ y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ τ t) h
  refine computable_binary_composition_computable_function_closure_5 ?_ ?_
  · rw [F_b_relation hτ hθ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_real_decomposition, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  · rw [F_b_relation hτ hθ, ← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, e, second_fderiv_complex_linear hτ h,
      inverse_sq_list.linear_map_preserves_reduction d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_real_decomposition, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun l _ => ?_)
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
      ring

end wirtinger_coefficients

theorem main_implication_chain_7 : base_hypotheses_spectral_sl2_analytic_3 → pullback_metric_transformation := fun L n g θ τ y₀ h p => by
  have c : ContinuousAt τ y₀ := (inverse_sq_list.mollified_smooth L.e_two_arg_function h).continuousAt
  filter_upwards [eventually_eventually_nhds.2 (show ∀ᶠ t in 𝓝 y₀, DifferentiableAt ℂ τ t from h), c.eventually p]
    with y hy q
  have s : ContDiffAt ℝ ∞ τ y := inverse_sq_list.mollified_smooth L.e_two_arg_function hy
  refine ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨?_, ?_⟩⟩
  · refine ContDiffAt.sum (s := Finset.univ) (f := fun i z => θ (τ z) i * fderiv ℝ τ z (Pi.single j 1) i) fun i _ => ?_
    exact (contDiffAt_pi.1 (q.1.comp y s) i).mul
      (contDiffAt_pi.1 ((s.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const) i)
  · rw [(wirtinger_coefficients.both s hy q.1 j k).1, Finset.sum_comm]
    simp only [pull, Matrix.mul_apply, Finset.sum_mul, (q.2 _ _).1]
    rfl
  · rw [(wirtinger_coefficients.both s hy q.1 j k).2, (wirtinger_coefficients.both s hy q.1 k j).2, (s.isSymmSndFDerivAt (by simp)).eq (Pi.single k 1),
      Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
    rw [(q.2 l i).2]
    ring

end ideal_saturation_main_theorems.spectral_sl2_analytic
