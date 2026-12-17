import Proofs.lattice_theta_classification

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem local_analytic_inverse_exists_matrix_quadratic_forms {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {Φ : E → F} {e : E}
    (hΦ : AnalyticAt ℂ Φ e) (hinj : ∀ v, fderiv ℂ Φ e v = 0 → v = 0) :
    ∃ r : F → E, AnalyticAt ℂ r (Φ e) ∧ ∀ᶠ y in 𝓝 e, r (Φ y) = y := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ F
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℂ Φ e : E →ₗ[ℂ] F)
    (LinearMap.ker_eq_bot'.2 hinj)
  let L' : F →L[ℂ] E := LinearMap.toContinuousLinearMap L
  have hA : AnalyticAt ℂ (L' ∘ Φ) e := (L'.analyticAt _).comp hΦ
  have hD : HasStrictFDerivAt (L' ∘ Φ) ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) e := by
    refine (L'.hasStrictFDerivAt.comp e hΦ.hasStrictFDerivAt).congr_fderiv ?_
    ext v
    exact LinearMap.congr_fun hL v
  have hS := (hD.toOpenPartialHomeomorph _).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source hA
    hD.hasFDerivAt.fderiv
  exact ⟨(hD.toOpenPartialHomeomorph _).symm ∘ L', AnalyticAt.comp hS (L'.analyticAt _), hD.eventually_left_inverse⟩

private theorem theta_structure_matrix_quadratic_forms.compact_preimage_of_scalar_multiples (h : theta_structure_matrix_quadratic_forms f Λ) (R : ℝ) : ∃ T : Set (ℂ × (Fin g → ℂ)), IsCompact T ∧
    ∀ x, ‖x‖ < R → (∃ z, ∃ a : ℂ, x = a • f z) → ∃ y ∈ T, y.1 • f y.2 = x := by
  obtain ⟨K, hK, h_compact⟩ := h.compact
  obtain ⟨m, hm, minpoly_nat_degree_ne_zero⟩ := hK.exists_forall_le' h.differentiable.continuous.norm.continuousOn
    fun z _ => norm_pos_iff.2 (h.ne_zero z)
  refine ⟨Metric.closedBall 0 (R / m) ×ˢ K, (isCompact_closedBall _ _).prod hK, ?_⟩
  rintro _ hx ⟨z, a, rfl⟩
  obtain ⟨w, hw, hzw⟩ := h_compact z
  obtain ⟨c, hc⟩ := (h.fibre z w).2 hzw
  rw [hc, smul_smul] at hx ⊢
  refine ⟨(a * c, w), ⟨?_, hw⟩, rfl⟩
  rw [mem_closedBall_zero_iff, le_div_iff₀ hm]
  exact (mul_le_mul_of_nonneg_left (minpoly_nat_degree_ne_zero w hw) (norm_nonneg _)).trans ((norm_smul _ _).ge.trans hx.le)

omit [Fintype ι] in
private theorem theta_structure_matrix_quadratic_forms.continuous_nnreal_smul (h : theta_structure_matrix_quadratic_forms f Λ) : Continuous fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2 :=
  continuous_fst.smul (h.differentiable.continuous.comp continuous_snd)

omit [Fintype ι] in
private theorem theta_structure_matrix_quadratic_forms.local_representation_near_nonzero (h : theta_structure_matrix_quadratic_forms f Λ) {w z : Fin g → ℂ} {c a : ℂ} (hc : c ≠ 0)
    (hz : a • f z = c • f w) {N : Set (ℂ × (Fin g → ℂ))} (hN : N ∈ 𝓝 (c, w)) :
    ∀ᶠ y in 𝓝 (a, z), ∃ y' ∈ N, y'.1 • f y'.2 = y.1 • f y.2 := by
  have ha : a ≠ 0 := fun e => smul_ne_zero hc (h.ne_zero w) (by rw [← hz, e, zero_smul])
  have hΛ : z - w ∈ Λ := (h.fibre z w).1 ⟨a⁻¹ * c, by rw [mul_smul, ← hz, inv_smul_smul₀ ha]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne_zero w)
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : f w i ≠ 0 := hi
  have hf : Continuous fun u => f u i := (continuous_apply i).comp h.differentiable.continuous
  have hshift : Continuous fun y : ℂ × (Fin g → ℂ) => y.2 - (z - w) := continuous_snd.sub continuous_const
  have hden : f (z - (z - w)) i ≠ 0 := by rwa [sub_sub_cancel]
  have hcd : ContinuousAt (fun y : ℂ × (Fin g → ℂ) => f (y.2 - (z - w)) i) (a, z) := (hf.comp hshift).continuousAt
  have hθ : ContinuousAt (fun y : ℂ × (Fin g → ℂ) => (y.1 * f y.2 i / f (y.2 - (z - w)) i, y.2 - (z - w))) (a, z) :=
    ((continuous_fst.mul (hf.comp continuous_snd)).continuousAt.div hcd hden).prodMk
      hshift.continuousAt
  have complex_sign_to_zmod2 : (a * f z i / f (z - (z - w)) i, z - (z - w)) = (c, w) := by
    have := congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [sub_sub_cancel, this, mul_div_cancel_right₀ _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  filter_upwards [hθ.preimage_mem_nhds (show N ∈ 𝓝 (_, _) by rwa [complex_sign_to_zmod2]), hcd.eventually_ne hden] with y hy hy1
  refine ⟨_, hy, ?_⟩
  obtain ⟨b, hb⟩ := (h.fibre y.2 (y.2 - (z - w))).2 (by rwa [sub_sub_cancel])
  have main_hypothesis_chain_two_unconditional : f y.2 i = b * f (y.2 - (z - w)) i := congrFun hb i
  dsimp only
  rw [main_hypothesis_chain_two_unconditional, ← mul_assoc, mul_div_cancel_right₀ _ hy1, mul_smul, ← hb]

private theorem theta_structure_matrix_quadratic_forms.local_cover_of_span_near_nonzero (h : theta_structure_matrix_quadratic_forms f Λ) (w : Fin g → ℂ) {c : ℂ} (hc : c ≠ 0)
    {N : Set (ℂ × (Fin g → ℂ))} (hN : N ∈ 𝓝 (c, w)) :
    ∀ᶠ x in 𝓝 (c • f w), (∃ z, ∃ a : ℂ, x = a • f z) → ∃ y ∈ N, y.1 • f y.2 = x := by
  obtain ⟨T, hT, eval_nonzero_3⟩ := h.compact_preimage_of_scalar_multiples (‖c • f w‖ + 1)
  let V := interior {y : ℂ × (Fin g → ℂ) | ∃ y' ∈ N, y'.1 • f y'.2 = y.1 • f y.2}
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := ((hT.diff (isOpen_interior : IsOpen V)).image h.continuous_nnreal_smul).isClosed
  have hx0 : c • f w ∉ (fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2) '' (T \ V) := by
    rintro ⟨y, hy, e⟩
    exact hy.2 (mem_interior_iff_mem_nhds.2 (h.local_representation_near_nonzero hc e hN))
  filter_upwards [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isOpen_compl.mem_nhds hx0,
    continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one ‖c • f w‖)] with x hx hR hcone
  obtain ⟨y, hy, rfl⟩ := eval_nonzero_3 x hR hcone
  have hV : y ∈ V := not_not.1 fun hV => hx ⟨y, ⟨hy, hV⟩, rfl⟩
  have := interior_subset hV
  exact this

theorem theta_structure_matrix_quadratic_forms.exists_gaussian_embedding (h : theta_structure_matrix_quadratic_forms f Λ) (w : Fin g → ℂ) {c : ℂ} (hc : c ≠ 0) :
    ∃ (p : (ι → ℂ) → Fin g → ℂ) (q : (ι → ℂ) → ℂ), AnalyticAt ℂ p (c • f w) ∧ AnalyticAt ℂ q (c • f w) ∧
      p (c • f w) = w ∧ ∀ᶠ x in 𝓝 (c • f w), (∃ z, ∃ a : ℂ, x = a • f z) → x = q x • f (p x) := by
  have hf : AnalyticAt ℂ f w :=
    analytic_on_nhd_of_differentiable isOpen_univ h.differentiable.differentiableOn w (Set.mem_univ w)
  have hD := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, w))).smul
    ((h.differentiable w).hasFDerivAt.comp (c, w) hasFDerivAt_snd)
  obtain ⟨r, hr, lead_neq_r⟩ := local_analytic_inverse_exists_matrix_quadratic_forms (Φ := fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2) (e := (c, w))
    (analyticAt_fst.smul (AnalyticAt.comp hf analyticAt_snd)) (by
      rintro ⟨a, t⟩ boolean_component_weight
      rw [show fderiv ℂ (fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2) (c, w) = _ from hD.fderiv] at boolean_component_weight
      have hrel : c • fderiv ℂ f w t + a • f w = 0 := by simpa using boolean_component_weight
      have ht : t = 0 := h.fderiv_condition w t (c⁻¹ * -a) (by
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left hrel, inv_smul_smul₀ hc])
      have ha : a = 0 := by simpa [ht, h.ne_zero w] using hrel
      rw [ha, ht, Prod.mk_zero_zero])
  refine ⟨fun x => (r x).2, fun x => (r x).1, analyticAt_snd.comp hr, analyticAt_fst.comp hr,
    congrArg Prod.snd lead_neq_r.self_of_nhds, ?_⟩
  filter_upwards [h.local_cover_of_span_near_nonzero w hc lead_neq_r] with x hx hcone
  obtain ⟨y, hy, rfl⟩ := hx hcone
  rw [show r (y.1 • f y.2) = y from hy]

theorem theta_structure_matrix_quadratic_forms.span_of_f_is_closed (h : theta_structure_matrix_quadratic_forms f Λ) : IsClosed {x | ∃ z, ∃ a : ℂ, x = a • f z} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨T, hT, eval_nonzero_3⟩ := h.compact_preimage_of_scalar_multiples (‖x‖ + 1)
  obtain ⟨y, -, rfl⟩ := closure_minimal (fun u hu => eval_nonzero_3 u hu.1 hu.2) (hT.image h.continuous_nnreal_smul).isClosed
    ((isOpen_lt continuous_norm continuous_const).inter_closure ⟨lt_add_one ‖x‖, hx⟩)
  exact ⟨y.2, y.1, rfl⟩

end matrix_quadratic_forms
