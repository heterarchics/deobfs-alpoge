import Proofs.fiber_bijection_interpolation
import Proofs.fiber_approximation_interpolation

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : integral_data k d} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

theorem good_parametrization_structure.disconnected_components_nearby (H : good_parametrization_structure φ f b u x) {β : ℂ} {p p' : B →ₐ[ℂ] ℂ} (hp : p ∈ adjoin_element_of_sequence φ β) (hp' : p' ∈ adjoin_element_of_sequence φ β)
    (kernel_nonzero : p ≠ p') (h : Fin k → B) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.def_X (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.def_X (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.def_X (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - p (h a)‖ < ε ∧ ‖w' (h a) - p' (h a)‖ < ε := by
  obtain ⟨y, hy, hy'⟩ := separating_element_for_finite_set_discriminant_fiber_algebra ((H.finite β).subset (sdiff_subset (t := {p}))) (x := p) (by simp)
  have hδ : 0 < min ε (1 / 2) := lt_min hε one_half_pos
  have hlt : ∀ c : ℂ, ‖c - 1‖ < 1 / 2 → 1 / 2 < ‖c‖ := fun c hc => by
    have := norm_sub_norm_le (1 : ℂ) c
    rw [norm_one, norm_sub_rev] at this
    linarith
  let g : Option (Fin k) → B := fun o => o.elim y h
  obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff_ball.1
    ((H.basis.fiber_approximation_nearby β (fun _ : Unit => y) one_half_pos).and
      ((H.basis.fiber_cardinality_approximation H.pos (H.finite β) hp g hδ).and
        (H.basis.fiber_cardinality_approximation H.pos (H.finite β) hp' g hδ)))
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨h₀, h₁⟩
  obtain ⟨T, hs, hT, hT'⟩ := ((H.cofinite.filter_mono (nhdsNE_le_cofinite β)).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_mem_set.2 (ball_mem_nhds β h₀))).and
      eventually_mem_nhdsWithin)).exists
  obtain ⟨-, h₂, h₃⟩ := hr T (ball_subset_ball h₁.le hT)
  obtain ⟨w, rfl, hw⟩ := h₂ (H.branch_cardinality_equality hs)
  obtain ⟨w', e, hw'⟩ := h₃ (H.branch_cardinality_equality hs)
  have e : w' φ = w φ := e
  obtain ⟨hz, int_mv_polynomial_eval⟩ := H.algebraic_map_in_universe hs
  obtain ⟨hz', w_relation_result⟩ := H.algebraic_map_in_universe (w := w') (e ▸ hs)
  have hm : (w φ, w f) ∈ u.def_X (ball β r \ {β}) := ⟨⟨hT, hT'⟩, hz.2⟩
  refine ⟨w, w', e, hm, ⟨e ▸ ⟨hT, hT'⟩, hz'.2⟩, fun hc => ?_,
    fun a => ⟨(hw (some a)).trans_le (min_le_left _ _), (hw' (some a)).trans_le (min_le_left _ _)⟩⟩
  have hsub : connectedComponentIn (u.def_X (ball β r \ {β})) (w φ, w f) ⊆ u.def_X univ := fun z hz =>
    ⟨mem_univ _, (connectedComponentIn_subset _ _ hz).2⟩
  have h₄ : ‖w y - p y‖ < 1 / 2 := (hw none).trans_le (min_le_right _ _)
  have h₅ : ‖w' y - p' y‖ < 1 / 2 := (hw' none).trans_le (min_le_right _ _)
  rw [hy] at h₄
  rw [hy' p' ⟨hp', kernel_nonzero.symm⟩, sub_zero] at h₅
  obtain ⟨z, hz, int_mv_polynomial_eval⟩ := isPreconnected_connectedComponentIn.intermediate_value hc (mem_connectedComponentIn hm)
    ((H.fiber_map_continuous y).norm.mono hsub) (show (1 / 2 : ℝ) ∈ _ from ⟨by simpa only [w_relation_result] using h₅.le,
      by simpa only [int_mv_polynomial_eval] using (hlt _ h₄).le⟩)
  have int_mv_polynomial_eval : ‖x z y‖ = 1 / 2 := int_mv_polynomial_eval
  obtain ⟨q, hq, hq'⟩ := (hr z.1 (ball_subset_ball h₁.le (connectedComponentIn_subset _ _ hz).1.1)).1 (x z)
    (H.point z (hsub hz)).1
  have h₆ := hq' ()
  rcases eq_or_ne q p with rfl | hqp
  · exact (hlt _ (hy ▸ h₆)).ne' int_mv_polynomial_eval
  · rw [hy' q ⟨hq, hqp⟩, sub_zero] at h₆
    exact h₆.ne int_mv_polynomial_eval

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
