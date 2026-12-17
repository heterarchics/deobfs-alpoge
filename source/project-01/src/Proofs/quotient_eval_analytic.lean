import Proofs.local_analytic_factorization
import Proofs.schwarz_pick_form_properties
import Proofs.directional_deriv_polynomial
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace bounded_height_and_index
variable {m n r N e : ℕ} {f h : hermitian_complex_structure N} {x : E N}

def isomorphic_extension_criterion (f h : hermitian_complex_structure N) (x : E N) : ℂ := eval x f / eval x h

theorem eval_analytic_at (f : hermitian_complex_structure N) (x : E N) : AnalyticAt ℂ (fun z => eval z f) x := AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)
theorem and_of_pred (h0 : eval x h ≠ 0) : AnalyticAt ℂ (isomorphic_extension_criterion f h) x := (eval_analytic_at f x).div (eval_analytic_at h x) h0

theorem val_compatibility (h0 : eval x h ≠ 0) (w : E N) :
    ∑ i, eval x (h * pderiv i f - f * pderiv i h) / eval x h ^ 2 * w i = fderiv ℂ (isomorphic_extension_criterion f h) x w := by
  have d2 := (directional_deriv_poly_homogeneous.computable_snd_snd_triple (directional_deriv_poly_homogeneous.span_single x w) f).fun_div (directional_deriv_poly_homogeneous.computable_snd_snd_triple (directional_deriv_poly_homogeneous.span_single x w) h) (by simpa using h0)
  rw [(directional_deriv_poly_homogeneous.matrix_det_factorization (and_of_pred h0).differentiableAt w).unique d2]
  simp only [zero_smul, add_zero, map_sub, map_mul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem matrix_det_factorization (L : Fin r × Fin n → E (r * n) →L[ℂ] ℂ) (u : Fin r × Fin n → E (r * n)) :
    (Matrix.of fun a b => L b (u a)).det = (Matrix.of fun a k => u a (finProdFinEquiv k)).det *
      (Matrix.of fun k b => L b (Pi.single (finProdFinEquiv k) 1)).det := by
  rw [← det_mul]
  congr 1
  ext a b
  rw [mul_apply, of_apply]
  conv_lhs => rw [pi_eq_sum_univ' (u a), map_sum, ← finProdFinEquiv.sum_comp]
  simp only [map_smul, smul_eq_mul, of_apply]

section
variable (hf : f.IsHomogeneous e) (hh : h.IsHomogeneous e)
include hf hh
theorem successor_via {t : ℂ} (t0 : t ≠ 0) (x : E N) : isomorphic_extension_criterion f h (t • x) = isomorphic_extension_criterion f h x := by
  rw [isomorphic_extension_criterion, isomorphic_extension_criterion, directional_deriv_poly_homogeneous.successor_via hf, directional_deriv_poly_homogeneous.successor_via hh, mul_div_mul_left _ _ (pow_ne_zero _ t0)]
theorem field_extension_height_bound_main (h0 : eval x h ≠ 0) {t : ℂ} (t0 : t ≠ 0) (a : ℂ) (w : E N) :
    fderiv ℂ (isomorphic_extension_criterion f h) (t • x) (t • (a • x + w)) = fderiv ℂ (isomorphic_extension_criterion f h) x w := by
  have h1 : eval (t • x) h ≠ 0 := by
    rw [directional_deriv_poly_homogeneous.successor_via hh]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  have e1 : fderiv ℂ (isomorphic_extension_criterion f h) x x = 0 := (directional_deriv_poly_homogeneous.matrix_det_factorization (and_of_pred h0).differentiableAt x).unique
    ((hasDerivAt_const (0 : ℂ) (isomorphic_extension_criterion f h x)).congr_of_eventuallyEq (by
      filter_upwards [(by fun_prop : ContinuousAt (fun s : ℂ => 1 + s) 0).eventually_ne (y := 0) (by simp)] with s s0
      rw [← successor_via hf hh s0 x, add_smul, one_smul]))
  have e2 := (directional_deriv_poly_homogeneous.matrix_det_factorization (and_of_pred (f := f) h1).differentiableAt (t • (a • x + w))).unique
    ((directional_deriv_poly_homogeneous.matrix_det_factorization (and_of_pred (f := f) h0).differentiableAt (a • x + w)).congr_of_eventuallyEq (.of_forall fun s => by
      dsimp only
      rw [smul_comm s t, ← smul_add, successor_via hf hh t0]))
  rw [e2, map_add, map_smul, e1, smul_zero, zero_add]
end

variable {σ : monomial_kind} {J J' : Type} {G : J → hermitian_complex_structure σ.N} {G' : J' → hermitian_complex_structure σ.N'} {P : algebraic_patch_data σ ℂ} {β : Fin σ.q}

theorem jacobian_det_quotient_formula_quotient_eval_jacobian_determinant {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) (w : Fin σ.r × Fin σ.n → E σ.N') : P.eval_2 (RingHom.id ℂ) β x w =
    isomorphic_extension_criterion (P.u β) (P.h β) x * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
      fderiv ℂ (isomorphic_extension_criterion (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) x (w a)).det :=
  congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun a _ => val_compatibility h0 (w a)))

theorem linear_map_preserves_reduction {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (h0 : eval (p y) (P.h β) ≠ 0)
    (u : Fin σ.r × Fin σ.n → E (σ.r * σ.n)) : P.eval_2 (RingHom.id ℂ) β (p y) (fun a => fderiv ℂ p y (u a)) =
      (Matrix.of fun a k => u a (finProdFinEquiv k)).det * P.eval_2 (RingHom.id ℂ) β (p y) (main_result_6_2 p y) := by
  rw [jacobian_det_quotient_formula_quotient_eval_jacobian_determinant h0 (main_result_6_2 p y), mul_left_comm, jacobian_det_quotient_formula_quotient_eval_jacobian_determinant h0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (matrix_det_factorization (fun b => fderiv ℂ (isomorphic_extension_criterion (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) (p y) ∘L fderiv ℂ p y) u)

theorem hom (hP : patching_condition G G' P) {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) {t : ℂ} (t0 : t ≠ 0) : eval (t • x) (P.h β) ≠ 0 ∧
    ∀ (a : Fin σ.r × Fin σ.n → ℂ) (w : Fin σ.r × Fin σ.n → E σ.N'),
      P.eval_2 (RingHom.id ℂ) β (t • x) (fun i => t • (a i • x + w i)) = P.eval_2 (RingHom.id ℂ) β x w := by
  obtain ⟨a1, a2, a3⟩ := hP.hom β
  have h1 : eval (t • x) (P.h β) ≠ 0 := by
    rw [directional_deriv_poly_homogeneous.successor_via a1]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  refine ⟨h1, fun a w => ?_⟩
  rw [jacobian_det_quotient_formula_quotient_eval_jacobian_determinant h0, jacobian_det_quotient_formula_quotient_eval_jacobian_determinant h1, successor_via a2 a1 t0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => field_extension_height_bound_main ((a3 _).2 _) a1 h0 t0 _ _))

theorem inequality_n_times_h_over_Q {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (h0 : eval (p y) (P.h β) ≠ 0) :
    (∀ i, AnalyticAt ℂ (fun z => P.scaled_y0 (RingHom.id ℂ) β (p z) i) y) ∧ P.eval_2 (RingHom.id ℂ) β (p y) (main_result_6_2 p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        primrec_encode_pair_iff (fun z => P.scaled_y0 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det := by
  have k : ∀ i, AnalyticAt ℂ (fun z => P.scaled_y0 (RingHom.id ℂ) β (p z) i) y := fun i =>
    analyticAt_pi_iff.2 fun j => AnalyticAt.comp (g := isomorphic_extension_criterion (P.ψ β i j) (P.h β)) (and_of_pred h0) a
  refine ⟨k, (jacobian_det_quotient_formula_quotient_eval_jacobian_determinant h0 _).trans (congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => ?_)))⟩
  exact congrArg (· (Pi.single (finProdFinEquiv i) 1))
    (((and_of_pred (f := P.ψ β b.1 (σ.S β b.1 b.2)) h0).differentiableAt.hasFDerivAt.comp y a.differentiableAt.hasFDerivAt).unique
      (hasFDerivAt_pi'.1 (k b.1).differentiableAt.hasFDerivAt (σ.S β b.1 b.2)))

theorem non_degeneracy_transfer_matrix_transcendence (hP : patching_condition G G' P) {p p' : E (σ.r * σ.n) → E σ.N'} {τ : E (σ.r * σ.n) → E (σ.r * σ.n)}
    {s : E (σ.r * σ.n) → ℂ} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (a' : AnalyticAt ℂ p' (τ y)) (pt_second_component : AnalyticAt ℂ τ y)
    (as : AnalyticAt ℂ s y) (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (h0 : eval (p y) (P.h β) ≠ 0) :
    eval (p' (τ y)) (P.h β) ≠ 0 ∧ (to_matrix (fderiv ℝ τ y)).det * P.eval_2 (RingHom.id ℂ) β (p' (τ y)) (main_result_6_2 p' (τ y)) =
      P.eval_2 (RingHom.id ℂ) β (p y) (main_result_6_2 p y) := by
  obtain ⟨s0, e0⟩ := q.self_of_nhds
  obtain ⟨h1, h2⟩ := hom hP h0 s0
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) ((a'.differentiableAt.hasFDerivAt.comp y pt_second_component.differentiableAt.hasFDerivAt).unique
      ((as.differentiableAt.hasFDerivAt.fun_smul a.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (q.mono fun _ h => h.2)))
  rw [← e0] at h1
  refine ⟨h1, ?_⟩
  rw [← h2 fun i => (s y)⁻¹ * fderiv ℂ s y (Pi.single (finProdFinEquiv i) 1), ← e0, ← det_transpose,
    ← det_submatrix_equiv_self finProdFinEquiv, (pt_second_component.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine (linear_map_preserves_reduction h1 fun i => fderiv ℂ τ y (Pi.single (finProdFinEquiv i) 1)).symm.trans (congrArg _ (funext fun i => ?_))
  rw [d, smul_add, smul_smul, mul_inv_cancel_left₀ s0, add_comm]
  rfl

end bounded_height_and_index

open bounded_height_and_index in
theorem full_hypothesis_implies_cramer_determinant_formula : full_hypothesis_bundle_spectral_sl2_analytic → cramer_determinant_formula := by
  intro o σ J J' G G' P Z ε hP pj
  have pt := o.torsion_bound_explicit (σ.r * σ.n) σ.N' 0 J' Z.M G' ε
  have cl := o.trace_product_vanishing_contraction σ.N' J' G'
  choose Q hQ using fun x : Z.M => (pj.c_prime_is_valid _).1 (Z.c_prime_is_valid x) x (mem_chart_source _ x)
  refine ⟨?_, fun t x m β w hw => ?_, fun p y β => inequality_n_times_h_over_Q⟩
  · have k := fun x => hP.matrix_factorization_consequence ℂ (RingHom.id ℂ) _ ((cl _).1.2 (hQ x).2.self_of_nhds.2.1)
    choose B hB using fun x => (k x).1
    have key : ∀ (c : refined_local_solution_data (σ.r * σ.n) Z.M) p x β, sieve_parameter_conditions G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
        pullback_scalar_scaled (fun x => P.eval_2 (RingHom.id ℂ) (B x) (Q x (chartAt (E (σ.r * σ.n)) x x))
          (main_result_6_2 (Q x) (chartAt (E (σ.r * σ.n)) x x))) c (c x) = P.eval_2 (RingHom.id ℂ) β (p (c x)) (main_result_6_2 p (c x)) := by
      intro c p x β hp h0
      obtain ⟨-, t, s, snd_equivariant_maps_and_constructible_functions_2, w⟩ := (pt c _ p (Q x) x).2 ((pt c c p p x).1 hp).1 ((pt _ c _ p x).1 (hQ x)).1
      have u := (hQ x).2.self_of_nhds
      have e : (chartAt (E (σ.r * σ.n)) x ∘ c.symm) (c x) = chartAt (E (σ.r * σ.n)) x x := congrArg _ (c.left_inv hp.1)
      obtain ⟨h1, h2⟩ := non_degeneracy_transfer_matrix_transcendence (p' := Q x) hP hp.2.self_of_nhds.1.1 (by rw [e]; exact u.1.1) t snd_equivariant_maps_and_constructible_functions_2 w h0
      rw [e] at h1 h2
      rw [pullback_scalar_scaled, toP, c.left_inv hp.1, ← h2]
      exact congrArg₂ (fun a b : ℂ => a * b) rfl ((((k x).2 β h1).2 _ (hB x)).2 _ fun a =>
        ((cl _).2.1 u.2.1 _).2 ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv a) 1, by rw [zero_smul, zero_add]; rfl⟩))
    refine ⟨_, fun x => ⟨_, Z.c_prime_is_valid x, mem_chart_source _ x, ?_⟩, fun c p x β _ => key c p x β⟩
    have q := hQ x
    have n0 : eval (Q x (chartAt (E (σ.r * σ.n)) x x)) (P.h (B x)) ≠ 0 := hB x
    generalize chartAt (E (σ.r * σ.n)) x = c at q n0 ⊢
    generalize Q x = p at q n0
    generalize B x = β at n0
    have a := q.2.self_of_nhds.1.1
    have f : AnalyticAt ℂ (fun y => isomorphic_extension_criterion (P.u β) (P.h β) (p y) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        primrec_encode_pair_iff (fun z => P.scaled_y0 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det) (c x) := by
      refine (AnalyticAt.comp (g := isomorphic_extension_criterion (P.u β) (P.h β)) (and_of_pred n0) a).mul ?_
      simp only [det_apply', of_apply]
      exact Finset.analyticAt_fun_sum _ fun π _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
        analyticAt_pi_iff.1 (zero_not_in_domain_I.analytic_at_component ((inequality_n_times_h_over_Q a n0).1 _) _) _)
    refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
    filter_upwards [((pt c c p p x).1 q).2, (AnalyticAt.comp (g := fun z => eval z (P.h β)) (eval_analytic_at _ _) a).continuousAt.eventually_ne n0,
      c.eventually_right_inverse' q.1, q.2] with y r n1 m u
    have t := key c p _ β r (by rw [m]; exact n1)
    rw [m] at t
    exact (t.trans (inequality_n_times_h_over_Q u.1.1 n1).2).symm
  · by_cases h0 : eval x (P.h β) = 0
    · exact mul_eq_zero_of_left (div_eq_zero_iff.2 (.inr h0)) _
    obtain ⟨z, e⟩ := pj.lines.2.ge ⟨x, m, rfl⟩
    have q := hQ z
    have hc := Z.c_prime_is_valid z
    generalize chartAt (E (σ.r * σ.n)) z = c at q hc
    generalize Q z = p at q
    have u := q.2.self_of_nhds
    rw [c.left_inv q.1, e] at u
    obtain ⟨a, a0, rfl⟩ := (((cl _).2.2.2.1 u.2.1.1).2.2 x m.1).1 u.2.2.1
    have h1 := (hom hP h0 (inv_ne_zero a0)).1
    rw [inv_smul_smul₀ a0] at h1
    choose b v ratio_le_sum_cross using fun i => (u.2.2.2 (w i)).1
      (((((cl _).2.2.2.2 _ pj.form u.2.1).2 a a0).2 _).1 (((cl _).2.1 m _).1 (hw i)))
    have e1 : w = fun i => a • ((a⁻¹ * b i) • p (c z) + fderiv ℂ p (c z) (a⁻¹ • v i)) := funext fun i => by
      rw [ratio_le_sum_cross, map_smul, mul_smul, ← smul_add, smul_inv_smul₀ a0]
    rw [e1, (hom hP h1 a0).2, linear_map_preserves_reduction h1, ← t.2 c p z β hc q h1, pullback_scalar_scaled, Pi.zero_apply, mul_zero, mul_zero]

end ideal_saturation_main_theorems.spectral_sl2_analytic
