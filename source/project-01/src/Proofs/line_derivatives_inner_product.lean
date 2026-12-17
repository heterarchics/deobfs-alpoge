import Proofs.fisher_metric_correction
set_option autoImplicit false

noncomputable section
open Filter Topology Complex Matrix
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace symplectic_intertwining
variable {n N : ℕ} {y v : E n}

theorem f_zero_distance {f g : E n → E N} {f' g' : E N} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => inner_product_def (f z) (g z)) (inner_product_def f' (g y) + inner_product_def (f y) g') y v := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.1 hf i).star.fun_mul (hasDerivAt_pi.1 hg i)
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at this
  exact this

theorem has_line_deriv_at_mul_complex {f g : E n → ℂ} {f' g' : ℂ} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => f z * g z) (f' * g y + f y * g') y v := by
  have := HasDerivAt.fun_mul hf hg
  simp only [zero_smul, add_zero] at this
  exact this

theorem analytic_implies_has_line_deriv_at {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) (v : E n) :
    HasLineDerivAt ℝ f (fderiv ℂ f y v) y v := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt v

theorem map_L_unit {c : E n → E n →L[ℂ] E N} {c' : E n →L[ℂ] E N} {w : E n → E n} {w' : E n} (hc : HasLineDerivAt ℝ c c' y v)
    (hw : HasLineDerivAt ℝ w w' y v) : HasLineDerivAt ℝ (fun z => c z (w z)) (c' (w y) + c y w') y v := by
  have := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E N) ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).clm_apply hw
  simp only [Function.comp, zero_smul, add_zero] at this
  exact this

theorem inner_smul_left_line_derivatives_inner_product (c : ℂ) (a b : E N) : inner_product_def (c • a) b = star c * inner_product_def a b := by rw [inner_product_def, inner_product_def, star_smul, smul_dotProduct, smul_eq_mul]
theorem inner_smul_right_line_derivatives_inner_product (c : ℂ) (a b : E N) : inner_product_def a (c • b) = c * inner_product_def a b := by rw [inner_product_def, inner_product_def, dotProduct_smul, smul_eq_mul]
theorem zeta_inner_product_additive (a b b' : E N) : inner_product_def a (b + b') = inner_product_def a b + inner_product_def a b' := dotProduct_add _ _ _
theorem inner_sub_right_2 (a b b' : E N) : inner_product_def a (b - b') = inner_product_def a b - inner_product_def a b' := dotProduct_sub _ _ _
theorem dot_product_self_nonzero {p : E n → E N} (h : nondegenerate_analytic_point p y) : inner_product_def (p y) (p y) ≠ 0 := fun z =>
  one_ne_zero (h.2 1 0 (by rw [one_smul, map_zero, add_zero]; open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.1 z)).1
theorem clear {x a b : E N} (h : inner_product_def x x ≠ 0) : fisher_metric_coefficient x a b = (inner_product_def b a * inner_product_def x x - inner_product_def x a * inner_product_def b x) / inner_product_def x x ^ 2 := by
  rw [fisher_metric_coefficient]; field_simp
end symplectic_intertwining
open symplectic_intertwining

theorem local_frame_properties_implies_second_order_chain_rule : local_frame_properties → second_order_chain_rule_identity := by
  intro fs n N p Y y u u' hp hY
  obtain ⟨ev, -, -, -, -, sum_is_type_fn, -⟩ := fs n N p Y y hp
  have z0 : ∀ z, nondegenerate_analytic_point p z → ∀ a, inner_product_def (fderiv ℂ p z a) (Y z - fderiv ℂ p z (correction_direction p Y z)) * inner_product_def (p z) (p z) -
      inner_product_def (p z) (Y z - fderiv ℂ p z (correction_direction p Y z)) * inner_product_def (fderiv ℂ p z a) (p z) = 0 := fun z hz a => by
    have := ((fs n N p Y z hz).2.2.2.2.1 _).1 rfl a
    rw [clear (dot_product_self_nonzero hz)] at this
    exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (dot_product_self_nonzero hz))
  have hw := ((sum_is_type_fn (hY.contDiffAt.restrict_scalars ℝ)).differentiableAt (by simp)).hasFDerivAt
  have hq : AnalyticAt ℂ (fun z => fderiv ℂ p z u') y :=
    ((ContinuousLinearMap.apply ℂ (E N) u').analyticAt _).comp hp.1.fderiv
  have hV := fun v => HasDerivAt.fun_sub (analytic_implies_has_line_deriv_at hY v) (map_L_unit (analytic_implies_has_line_deriv_at hp.1.fderiv v) (hw.hasLineDerivAt v))
  have key := fun v => HasDerivAt.unique
    (HasDerivAt.fun_sub (has_line_deriv_at_mul_complex (f_zero_distance (g := fun z => Y z - fderiv ℂ p z (correction_direction p Y z)) (analytic_implies_has_line_deriv_at hq v) (hV v)) (f_zero_distance (analytic_implies_has_line_deriv_at hp.1 v) (analytic_implies_has_line_deriv_at hp.1 v)))
      (has_line_deriv_at_mul_complex (f_zero_distance (g := fun z => Y z - fderiv ℂ p z (correction_direction p Y z)) (analytic_implies_has_line_deriv_at hp.1 v) (hV v)) (f_zero_distance (analytic_implies_has_line_deriv_at hq v) (analytic_implies_has_line_deriv_at hp.1 v))))
    (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) y).congr_of_eventuallyEq (ev.mono fun z hz => z0 z hz u')).hasLineDerivAt v)
  have nat_index_eq := key u
  have pair_two_eq_add := key (I • u)
  have a1 := z0 y hp u
  have a2 := z0 y hp u'
  have and_of_pred : P_monotone_decreasing (fderiv ℝ (correction_direction p Y) y) u = (1 / 2 : ℂ) • (fderiv ℝ (correction_direction p Y) y u + I • fderiv ℝ (correction_direction p Y) y (I • u)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.coe_smul]
    rfl
  rw [clear (dot_product_self_nonzero hp), clear (dot_product_self_nonzero hp), and_of_pred]
  congr 1
  generalize Y y - fderiv ℂ p y (correction_direction p Y y) = V at *
  simp only [map_smul, map_add, _root_.smul_apply, _root_.zero_apply, inner_smul_left_line_derivatives_inner_product, inner_smul_right_line_derivatives_inner_product, zeta_inner_product_additive, inner_sub_right_2,
    star_def, conj_I] at nat_index_eq pair_two_eq_add ⊢
  refine mul_left_cancel₀ (dot_product_self_nonzero hp) ?_
  have choice_alpha_exponential_bound := I_mul_I
  grind

end ideal_saturation_main_theorems.spectral_sl2_analytic
