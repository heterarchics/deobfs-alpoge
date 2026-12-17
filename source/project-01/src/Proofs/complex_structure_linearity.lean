import Proofs.smooth_chart_pullback

noncomputable section

open Filter Topology Complex Set
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.complex_structure_transfer

variable {n : ℕ}

theorem valuation_ratio_of_bases (y : E n) : complex_structure_I n y = I • y := by first | rfl | simp [complex_structure_I]

theorem formula_via_complex_structure (X : E n →L[ℝ] E n) (y : E n) : P_monotone_decreasing X y = (1 / 2 : ℝ) • (X y + I • X (I • y)) := by
  show (1 / 2 : ℝ) • (X y + complex_structure_I n (X (complex_structure_I n y))) = _
  rw [valuation_ratio_of_bases, valuation_ratio_of_bases]

theorem eval_finsupp_smul {P : E n →L[ℝ] E n} (h : commutes_with_I P) (a : ℂ) (y : E n) : P (a • y) = a • P y := by
  have e : ∀ z : E n, a • z = a.re • z + a.im • (I • z) := fun z => by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(z i)) * Complex.re_add_im a
  rw [e y, map_add, map_smul, map_smul, h, e (P y)]

theorem vanishes_on_special (a : ℂ) (X Y : E n →L[ℝ] E n) (y : E n) : P_monotone_decreasing (a • X + Y) y = a • P_monotone_decreasing X y + P_monotone_decreasing Y y := by
  rw [formula_via_complex_structure, formula_via_complex_structure, formula_via_complex_structure]
  ext i
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  ring

theorem unit_mul_cancellation {P Q M M₁ M₂ X₁ X₂ : E n →L[ℝ] E n} (hQ : commutes_with_I Q) (id : Q ∘L P = .id ℝ _) {a : ℂ}
    (h : P_monotone_decreasing (a • X₁ + X₂) = P_monotone_decreasing (P ∘L M ∘L Q)) (h₁ : P_monotone_decreasing X₁ = P_monotone_decreasing (P ∘L M₁ ∘L Q)) (h₂ : P_monotone_decreasing X₂ = P_monotone_decreasing (P ∘L M₂ ∘L Q)) :
    P_monotone_decreasing M = a • P_monotone_decreasing M₁ + P_monotone_decreasing M₂ := by
  have i : ∀ y, Q (P y) = y := fun y => DFunLike.congr_fun id y
  have q : ∀ y, Q (I • y) = I • Q y := hQ
  have k : ∀ {X M : E n →L[ℝ] E n}, P_monotone_decreasing X = P_monotone_decreasing (P ∘L M ∘L Q) → ∀ y, P_monotone_decreasing M y = Q (P_monotone_decreasing X (P y)) := fun h y => by
    rw [h, formula_via_complex_structure, formula_via_complex_structure]
    simp only [ContinuousLinearMap.comp_apply, map_smul, map_add, q, i]
  ext1 y
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, k h, k h₁, k h₂, ← eval_finsupp_smul hQ, ← map_add, vanishes_on_special]

theorem right_cancellation_invertible_operator {A X Y : E n →L[ℝ] E n} (hA : A.det ≠ 0) (h : X ∘L A = Y ∘L A) : X = Y := by
  ext1 y
  obtain ⟨z, rfl⟩ := (A.toContinuousLinearEquivOfDetNeZero hA).surjective y
  exact DFunLike.congr_fun h z

theorem inv_2 (e : OpenPartialHomeomorph (E n) (E n)) {f u : E n → E n} {U : Set (E n)} (hU : IsOpen U) (eq : EqOn e f U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ y ∈ U, (fderiv ℝ f y).det ≠ 0) (hu : ContDiffOn ℝ ∞ u U) {y₀ : E n} (h0 : y₀ ∈ U) (hs : y₀ ∈ e.source) :
    ∀ᶠ y in 𝓝 (e y₀), e.symm y ∈ U ∧ f (e.symm y) = y ∧ ContDiffAt ℝ ∞ (u ∘ e.symm) y ∧
      ∀ X, X ∘L fderiv ℝ f (e.symm y) = fderiv ℝ u (e.symm y) → fderiv ℝ (u ∘ e.symm) y = X := by
  filter_upwards [e.open_target.mem_nhds (e.map_source hs), (e.tendsto_symm hs).eventually (hU.mem_nhds h0)] with y ht m
  have lie_subalgebra_construction := hU.mem_nhds m
  have ev : e =ᶠ[𝓝 (e.symm y)] f := eventually_of_mem lie_subalgebra_construction eq
  have cf := hf.contDiffAt lie_subalgebra_construction
  have curry_pair := hu.contDiffAt lie_subalgebra_construction
  obtain ⟨A, hA⟩ : ∃ A : E n ≃L[ℝ] E n, (A : E n →L[ℝ] E n) = fderiv ℝ f (e.symm y) :=
    ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hd _ m)⟩
  have d : HasFDerivAt e (A : E n →L[ℝ] E n) (e.symm y) := by
    rw [hA]
    exact (cf.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq ev
  refine ⟨m, (eq m).symm.trans (e.right_inv ht), curry_pair.comp y (e.contDiffAt_symm ht d (cf.congr_of_eventuallyEq ev)), fun X hX => ?_⟩
  rw [((curry_pair.differentiableAt (by simp)).hasFDerivAt.comp y (e.hasFDerivAt_symm ht d)).fderiv, ← hX, ← hA]
  ext1 z
  simp

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {D : Set (E n × B)} {φ : E n × B → E n}

theorem normalized_domain_open (hD : IsOpen D) (t : B) : IsOpen {y | (y, t) ∈ D} := hD.preimage (Continuous.prodMk_left t)

theorem smooth_slice_of_smooth_function (sum_is_type_fn : ContDiffOn ℝ ∞ φ D) (t : B) : ContDiffOn ℝ ∞ (fun y => φ (y, t)) {y | (y, t) ∈ D} :=
  sum_is_type_fn.comp (contDiff_prodMk_left t).contDiffOn fun _ h => h

theorem smooth_partial_derivative_in_first_variable (hD : IsOpen D) (sum_is_type_fn : ContDiffOn ℝ ∞ φ D) (t v : B) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ (y, t) (0, v)) {y | (y, t) ∈ D} :=
  ((sum_is_type_fn.fderiv_of_isOpen hD (m := ∞) (by simp)).comp (contDiff_prodMk_left t).contDiffOn fun _ h => h).clm_apply contDiffOn_const

theorem linearity_of_second_partial_derivative (hD : IsOpen D) (sum_is_type_fn : ContDiffOn ℝ ∞ φ D) (ho : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) {t : B} {y : E n} (hy : (y, t) ∈ D)
    (a : ℂ) (v w : B) : fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, a • v + w)) y =
      a • fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, v)) y + fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, w)) y := by
  have lie_subalgebra_construction := (normalized_domain_open hD t).mem_nhds hy
  have d := fun v => (((smooth_partial_derivative_in_first_variable hD sum_is_type_fn t v).contDiffAt lie_subalgebra_construction).differentiableAt (by simp)).hasFDerivAt
  refine ((((d v).const_smul a).add (d w)).congr_of_eventuallyEq (eventually_of_mem lie_subalgebra_construction fun z hz => ?_)).fderiv
  have h1 := ((sum_is_type_fn.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)
  have e := h1.unique ((ho _ hz).hasFDerivAt.restrictScalars ℝ)
  have k : ∀ v, fderiv ℝ φ (z, t) (0, v) = fderiv ℂ (fun s => φ (z, s)) t v := fun v => DFunLike.congr_fun e v
  show fderiv ℝ φ (z, t) (0, a • v + w) = a • fderiv ℝ φ (z, t) (0, v) + fderiv ℝ φ (z, t) (0, w)
  rw [k, k, k, map_add, map_smul]

theorem conditional_mid {Z₀ Z : compact_riemannian_manifold_data n} (Ψ : Z₀.M ≃ₜ Z.M) (c : refined_local_solution_data n Z.M) (x : Z₀.M) : x ∈ (lift_2 Ψ c).source ↔ Ψ x ∈ c.source := by
  simp [lift_2]

variable {O : Set B} {Z : B → compact_riemannian_manifold_data n} {Z₀ : compact_riemannian_manifold_data n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
  {𝓢 : Set (∀ t, (Z t).M → ℂ)} {c₀ : refined_local_solution_data n Z₀.M} {c : ∀ t : O, refined_local_solution_data n (Z t).M} (L : local_chart_data_spectral_sl2_analytic O Z Z₀ Φ μ 𝓢 D c₀ c φ)
  (t : O) {x : Z₀.M} (hx : x ∈ c₀.source) (hD : (c₀ x, t.1) ∈ D)
include L hx hD

theorem weighted_pair_construction : Φ t x ∈ (c t).source ∧ c t (Φ t x) = φ (c₀ x, t) := by
  have := L.eq t _ hD
  rwa [c₀.left_inv hx] at this

theorem submodule_filter_set (v : B) : ∃ W, schanuel_constants (μ t v) (c t) W (Φ t x) := by
  obtain ⟨p1, p2⟩ := weighted_pair_construction L t hx hD
  have h := inv_2 (c₀.symm.trans (lift_2 (Φ t) (c t))) (normalized_domain_open L.isOpen t.1) (fun y hy => (L.eq t y hy).2) (smooth_slice_of_smooth_function L.smooth t.1)
    (fun y hy => (L.det _ hy).ne') (smooth_partial_derivative_in_first_variable L.isOpen L.smooth t.1 v) hD (by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨c₀.map_source hx, (conditional_mid _ _ _).2 (L.eq t _ hD).1⟩)
  rw [show (c₀.symm.trans (lift_2 (Φ t) (c t))) (c₀ x) = c t (Φ t x) from (L.eq t _ hD).2.trans p2.symm] at h
  refine ⟨_, L.c_prime_is_valid t, p1, h.mono fun y hy => ⟨hy.2.2.1, ?_⟩⟩
  obtain ⟨X, x1, C0prime_lower_bound⟩ := L.tuple_l_a_P_Q_R t _ v hy.1
  rw [hy.2.2.2 X C0prime_lower_bound, x1]
  exact congrArg (fun z => P_monotone_decreasing (pullback_endomorphism (μ t v) (c t) z)) hy.2.1.symm

theorem linear_map_preserves_reduction (hQ : commutes_with_I (toP (c t) (c t (Φ t x)))) (id : toP (c t) (c t (Φ t x)) ∘L continuous_linear_map (c t) (c t (Φ t x)) = .id ℝ _) (a : ℂ) (v w : B) :
    P_monotone_decreasing (μ t (a • v + w) (Φ t x)) = a • P_monotone_decreasing (μ t v (Φ t x)) + P_monotone_decreasing (μ t w (Φ t x)) := by
  obtain ⟨p1, p2⟩ := weighted_pair_construction L t hx hD
  choose X x1 C0prime_lower_bound using fun v => L.tuple_l_a_P_Q_R t _ v hD
  have k : ∀ v, P_monotone_decreasing (X v) = P_monotone_decreasing (continuous_linear_map (c t) (c t (Φ t x)) ∘L μ t v (Φ t x) ∘L toP (c t) (c t (Φ t x))) := fun v => by
    rw [x1, ← p2, pullback_endomorphism, (c t).left_inv p1]
  have e : X (a • v + w) = a • X v + X w := right_cancellation_invertible_operator (L.det _ hD).ne' (by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, C0prime_lower_bound, C0prime_lower_bound, C0prime_lower_bound]
    exact linearity_of_second_partial_derivative L.isOpen L.smooth L.holo hD a v w)
  exact unit_mul_cancellation hQ id (e ▸ k _) (k v) (k w)

theorem triple_span_set {c' : refined_local_solution_data n (Z t).M} (h1 : ContDiffAt ℝ ∞ (c' ∘ (c t).symm) (c t (Φ t x))) (h2 : 0 < (sqrt_eight_lambda_eta (c t) c' (c t (Φ t x))).det) :
    ContDiffAt ℝ ∞ (lift_2 (Φ t) c' ∘ c₀.symm) (c₀ x) ∧ 0 < (sqrt_eight_lambda_eta c₀ (lift_2 (Φ t) c') (c₀ x)).det := by
  rw [(weighted_pair_construction L t hx hD).2] at h1 h2
  have lie_subalgebra_construction := (normalized_domain_open L.isOpen t.1).mem_nhds hD
  have cf := (smooth_slice_of_smooth_function L.smooth t.1).contDiffAt lie_subalgebra_construction
  have ev : lift_2 (Φ t) c' ∘ c₀.symm =ᶠ[𝓝 (c₀ x)] (c' ∘ (c t).symm) ∘ fun y => φ (y, t) := eventually_of_mem lie_subalgebra_construction fun y hy => by
    show c' (Φ t (c₀.symm y)) = c' ((c t).symm (φ (y, t)))
    rw [← (L.eq t y hy).2, (c t).left_inv (L.eq t y hy).1]
  refine ⟨(ContDiffAt.comp (f := fun y => φ (y, t.1)) (c₀ x) h1 cf).congr_of_eventuallyEq ev, ?_⟩
  rw [sqrt_eight_lambda_eta, ev.fderiv_eq, fderiv_comp (f := fun y => φ (y, t.1)) (c₀ x) (h1.differentiableAt (by simp)) (cf.differentiableAt (by simp))]
  exact (mul_pos h2 (L.det _ hD)).trans_eq (LinearMap.det_comp _ _).symm

end ideal_saturation_main_theorems.spectral_sl2_analytic.complex_structure_transfer
