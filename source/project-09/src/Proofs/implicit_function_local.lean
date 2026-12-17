import Proofs.viscosity_solution_equiv

noncomputable section

open Filter Topology

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.implicit_function_roots_2.implicit_function

theorem implicit_function_theorem_implicit_function {n : ℕ} {f : complex_vector_main_multivariable_approximation n × ℂ → ℂ} {x : complex_vector_main_multivariable_approximation n} {t c : ℂ}
    (hf : ContDiffAt ℂ 1 f (x, t)) (hc : HasDerivAt (fun s => f (x, s)) c t) (hc0 : c ≠ 0)
    (h0 : f (x, t) = 0) :
    ∃ φ : complex_vector_main_multivariable_approximation n → ℂ, φ x = t ∧ DifferentiableAt ℂ φ x ∧ ∀ᶠ ξ in 𝓝 x, f (ξ, φ ξ) = 0 := by
  set D := fderiv ℂ f (x, t) with hd_def
  have hD : HasStrictFDerivAt f D (x, t) := hf.hasStrictFDerivAt one_ne_zero
  have hdc_2 : D ((0 : complex_vector_main_multivariable_approximation n), (1 : ℂ)) = c := by
    have h1 : HasDerivAt (fun s : ℂ => ((x, s) : complex_vector_main_multivariable_approximation n × ℂ)) ((0 : complex_vector_main_multivariable_approximation n), (1 : ℂ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (hD.hasFDerivAt.comp_hasDerivAt t h1).unique hc
  have hsplit : ∀ (u : complex_vector_main_multivariable_approximation n) (s : ℂ), D (u, s) = D (u, 0) + s * c := by
    intro u s
    have : ((u, s) : complex_vector_main_multivariable_approximation n × ℂ) = (u, 0) + s • ((0 : complex_vector_main_multivariable_approximation n), (1 : ℂ)) := by ext <;> simp
    rw [this, map_add, map_smul, hdc_2, smul_eq_mul]
  set Φ' : (complex_vector_main_multivariable_approximation n × ℂ) →L[ℂ] (complex_vector_main_multivariable_approximation n × ℂ) := (ContinuousLinearMap.fst ℂ (complex_vector_main_multivariable_approximation n) ℂ).prod D
    with diagonalize_cover_result
  set Ψ : (complex_vector_main_multivariable_approximation n × ℂ) →L[ℂ] (complex_vector_main_multivariable_approximation n × ℂ) := (ContinuousLinearMap.fst ℂ (complex_vector_main_multivariable_approximation n) ℂ).prod
      (c⁻¹ • (ContinuousLinearMap.snd ℂ (complex_vector_main_multivariable_approximation n) ℂ -
        (D.comp (ContinuousLinearMap.inl ℂ (complex_vector_main_multivariable_approximation n) ℂ)).comp (ContinuousLinearMap.fst ℂ (complex_vector_main_multivariable_approximation n) ℂ)))
    with hΨ
  have hleft : Function.LeftInverse Ψ Φ' := by
    rintro ⟨u, s⟩
    simp only [diagonalize_cover_result, hΨ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit u s]
    ext
    · rfl
    · simp only
      field_simp
      ring
  have hright : Function.RightInverse Ψ Φ' := by
    rintro ⟨u, r⟩
    simp only [diagonalize_cover_result, hΨ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit]
    ext
    · rfl
    · simp only
      field_simp
      ring
  set e := ContinuousLinearEquiv.equivOfInverse Φ' Ψ hleft hright
  have hΦ : HasStrictFDerivAt (fun p : complex_vector_main_multivariable_approximation n × ℂ => (p.1, f p))
      (e : (complex_vector_main_multivariable_approximation n × ℂ) →L[ℂ] (complex_vector_main_multivariable_approximation n × ℂ)) (x, t) :=
    hasStrictFDerivAt_fst.prodMk hD
  have himage : (((x, t) : complex_vector_main_multivariable_approximation n × ℂ).1, f (x, t)) = (x, 0) := by simp [h0]
  refine ⟨fun ξ => (hΦ.localInverse _ _ _ (ξ, 0)).2, ?_, ?_, ?_⟩
  · have h := hΦ.localInverse_apply_image
    rw [himage] at h
    simp only
    rw [h]
  · have hψ : DifferentiableAt ℂ (hΦ.localInverse _ _ _) (x, 0) := by
      have h := hΦ.to_localInverse.differentiableAt
      rwa [himage] at h
    have opaque_X_property_from_group_data : DifferentiableAt ℂ (fun ξ : complex_vector_main_multivariable_approximation n => ((ξ, 0) : complex_vector_main_multivariable_approximation n × ℂ)) x :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hψ.comp x opaque_X_property_from_group_data).snd
  · have homogeneous_form_eval_diophantine_approximation_main_2 := hΦ.eventually_right_inverse
    rw [himage] at homogeneous_form_eval_diophantine_approximation_main_2
    have htend : Tendsto (fun ξ : complex_vector_main_multivariable_approximation n => ((ξ, 0) : complex_vector_main_multivariable_approximation n × ℂ)) (𝓝 x) (𝓝 (x, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [htend.eventually homogeneous_form_eval_diophantine_approximation_main_2] with ξ hξ
    have h1 := congrArg Prod.fst hξ
    have h2 := congrArg Prod.snd hξ
    simp only at h1 h2
    have h_lift_preserves_pair : hΦ.localInverse _ _ _ (ξ, 0) = (ξ, (hΦ.localInverse _ _ _ (ξ, 0)).2) :=
      Prod.ext h1 rfl
    rw [← h_lift_preserves_pair]
    exact h2

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.implicit_function_roots_2.implicit_function
