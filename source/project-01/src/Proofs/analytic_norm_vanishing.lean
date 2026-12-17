import Proofs.analytic_ideal_saturation
import Proofs.gram_determinant_bound

set_option autoImplicit false
namespace ideal_saturation_main_theorems.analytic_coordinate_subalgebra
open Filter Topology derivation_frame_existence Matrix

theorem isomorphic_extension_criterion {Ψ W : ℂ → ℝ} {h : ℂ → ℂ} {κ κ' : ℝ} (s : local_lower_bound_via_analytic Ψ 0 κ) (a : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0)
    (e : ∀ᶠ t in 𝓝 0, Ψ t = ‖h t‖ ^ 2 * W t) (l : κ' ≤ κ) : local_lower_bound_via_analytic W 0 κ' := by
  obtain ⟨g, C, component_2, g_at_base, hg⟩ := s
  have q : ∀ t, h t ≠ 0 → ∀ x, ‖h t‖ ^ 2 * Real.exp ((g t - 2 * (Complex.log (h t / h 0) + Real.log ‖h 0‖)).re + x) = Real.exp ((g t).re + x) := fun t n x => by
    rw [← Real.exp_log (norm_pos_iff.2 n), ← Real.exp_nat_mul, ← Real.exp_add, two_mul, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.log_re,
      Complex.ofReal_re, norm_div, Real.log_div (norm_ne_zero_iff.2 n) (norm_ne_zero_iff.2 h0)]
    congr 1
    push_cast
    ring
  refine ⟨fun t => g t - 2 * (Complex.log (h t / h 0) + Real.log ‖h 0‖), C, component_2.sub (analyticAt_const.mul ((a.div_const.clog (by
    rw [div_self h0]; exact Complex.one_mem_slitPlane)).add analyticAt_const)), ?_, ?_⟩
  · have := q 0 h0 0
    rw [add_zero, add_zero, g_at_base, e.self_of_nhds] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0)) this
  · filter_upwards [hg, e, a.continuousAt.eventually_ne h0] with t h1 h2 h3
    refine le_of_mul_le_mul_left ?_ (pow_pos (norm_pos_iff.2 h3) 2)
    rw [add_sub_assoc, q t h3, ← h2]
    exact (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖t - 0‖])).trans h1

theorem to_nat_primrec (gb : gram_determinant_properties) (predicate_pullback_morphism : analytic_family_derivative_compatibility) : derivation_independence_property := by
  intro s N n d a b p c θ k A _ _ _ _ τ δ F m hF hτ li
  refine ⟨fun φ => (gb p _ _).2.1 (li φ), fun U Φ V o and_of_pred hV => ?_⟩
  obtain ⟨fg_implies_finite_span, pointwise_eq_of_family_eq⟩ := predicate_pullback_morphism s N n d a b p k A F U Φ hF o and_of_pred
  have t1 : ∀ y ∈ U, ∀ v, coefficient_true_branch d θ (fun y => span_2 (Φ y : A →+* ℂ) (logHeight_sum_bound d F)) y v = ∑ i, (v ᵥ* V y) i • bilinear_form_evaluation_ideal_saturation_main_theorems d θ F (Φ y) (δ i) := fun y hy v => by
    rw [coefficient_true_branch, pointwise_eq_of_family_eq p δ (v ᵥ* V y) y v fun x => ?_, map_sum]
    · exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    · conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, (hV y hy).2, smul_eq_mul, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  generalize (fun y => span_2 (Φ y : A →+* ℂ) (logHeight_sum_bound d F)) = G at fg_implies_finite_span t1
  have t2 : ∀ y ∈ U, ∀ v, ∑ j, v j • coefficient_true_branch d θ G y (Pi.single j 1) = coefficient_true_branch d θ G y v := fun y hy v => by
    simp only [t1 y hy, single_one_vecMul, Finset.smul_sum, smul_smul]
    simp only [vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm
  obtain ⟨h, ha, he⟩ : ∃ h : (Fin p → ℂ) → ℂ, AnalyticOnNhd ℂ h U ∧ ∀ y ∈ U, (V y).det = h y := by
    refine ⟨fun y => (of fun j i => fderiv ℂ (fun y' => Φ y' (τ i)) y (Pi.single j 1)).det, fun y hy => ?_, fun y hy => congrArg det (Matrix.ext fun j i => ?_)⟩
    · simp only [det_apply']
      exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (σ i) (1 : ℂ) : Fin p → ℂ)).analyticAt _).comp (and_of_pred (τ i) y hy).fderiv)
    · simp [(hV y hy).2, hτ, apply_ite (Φ y)]
  have h0 : ∀ y ∈ U, h y ≠ 0 := fun y hy => he y hy ▸ (hV y hy).1
  have algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ y ∈ U, atom_2 d θ G y = ‖h y‖ ^ 2 * teichmuller_product d θ δ F (Φ y) := fun y hy => by
    rw [← he y hy, teichmuller_product, ← (gb p _ _).2.2.1, atom_2]
    simp only [t1 y hy, single_one_vecMul]
    rfl
  have bound_card_product_function_space := fun y hy i j => (m.cont p U G fg_implies_finite_span (Pi.single i 1) (Pi.single j 1)).continuousAt (o.mem_nhds (x := y) hy)
  refine ⟨ContinuousOn.congr (f := fun y => atom_2 d θ G y / ‖h y‖ ^ 2) (fun y hy => ContinuousAt.continuousWithinAt (ContinuousAt.div (pade_approximation_main.gram_determinant_tendsto (bound_card_product_function_space y hy))
    ((ha y hy).continuousAt.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 y hy))))) fun y hy => ?_, fun y hy => ?_⟩
  · simp only [algebraic_dependence_scaling_algebraic_dependence_bounds y hy, mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 y hy)))]
  obtain ⟨c', c0, hc⟩ := pade_approximation_main.low (bound_card_product_function_space y hy) (Fintype.linearIndependent_iff.2 fun v e => congrFun (eq_zero_of_vecMul_eq_zero (hV y hy).1
    (funext (Fintype.linearIndependent_iff.1 (li (Φ y)) _ ((t1 y hy v).symm.trans ((t2 y hy v).symm.trans e))))))
  refine ⟨c * c', mul_pos m.pos c0, ?_⟩
  filter_upwards [hc, o.mem_nhds hy] with z h1 hz v
  have l : AnalyticAt ℂ (fun t : ℂ => z + t • v) 0 := by fun_prop
  have z0 : z + (0 : ℂ) • v ∈ U := by rwa [zero_smul, add_zero]
  refine isomorphic_extension_criterion (m.support p U G fg_implies_finite_span z hz (by
    rw [algebraic_dependence_scaling_algebraic_dependence_bounds z hz]; exact mul_pos (pow_pos (norm_pos_iff.2 (h0 z hz)) 2) ((gb p _ _).2.1 (li _))) v) (h := fun t => h (z + t • v))
    (AnalyticAt.comp (f := fun t : ℂ => z + t • v) (ha _ z0) l) (h0 _ z0) ((l.continuousAt.eventually (o.mem_nhds z0)).mono fun t ht => algebraic_dependence_scaling_algebraic_dependence_bounds _ ht) ?_
  rw [mul_assoc, ← t2 z hz]
  exact mul_le_mul_of_nonneg_left (h1 v) m.pos.le

end ideal_saturation_main_theorems.analytic_coordinate_subalgebra
