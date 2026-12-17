import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.implicit_function_roots

variable {k d : ℕ}

private theorem polynomial_eval_expansion_implicit_function_roots (u : integral_data k d) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : configuration_type_transcendence_size_parameter_2 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [integral_data.F, eval_finsetSum, mul_assoc]

private theorem polynomial_eval_cont_diff :
    ContDiff ℂ 1 fun z : (integral_data k d × ℂ) × ℂ => (z.1.1.F z.1.2).eval z.2 := by
  simp only [polynomial_eval_expansion_implicit_function_roots]
  fun_prop

theorem root_continuous_selection {w₀ : integral_data k d × ℂ} {Y₀ : ℂ} (hs : (w₀.1.F w₀.2).Separable)
    (hr : (w₀.1.F w₀.2).IsRoot Y₀) :
    ∃ (S : Set ((integral_data k d × ℂ) × ℂ)) (V : Set (integral_data k d × ℂ)) (g : integral_data k d × ℂ → ℂ),
      IsOpen S ∧ IsOpen V ∧ (w₀, Y₀) ∈ S ∧ w₀ ∈ V ∧ ContinuousOn g V ∧ DifferentiableAt ℂ g w₀ ∧
      (∀ w ∈ V, (w, g w) ∈ S ∧ (w.1.F w.2).IsRoot (g w)) ∧
      ∀ z ∈ S, (z.1.1.F z.1.2).IsRoot z.2 → z.1 ∈ V ∧ g z.1 = z.2 := by
  set P : (integral_data k d × ℂ) × ℂ → ℂ := fun z => (z.1.1.F z.1.2).eval z.2
  set Φ : (integral_data k d × ℂ) × ℂ → (integral_data k d × ℂ) × ℂ := fun z => (z.1, P z)
  set z₀ : (integral_data k d × ℂ) × ℂ := (w₀, Y₀)
  have hP : HasStrictFDerivAt P (fderiv ℂ P z₀) z₀ :=
    (polynomial_eval_cont_diff.contDiffAt).hasStrictFDerivAt one_ne_zero
  set L := fderiv ℂ P z₀
  set D : ((integral_data k d × ℂ) × ℂ) →L[ℂ] ((integral_data k d × ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (integral_data k d × ℂ) ℂ).prod L
  have hΦ : HasStrictFDerivAt Φ D z₀ := hasStrictFDerivAt_fst.prodMk hP
  have complexification_tensor_lift : L (0, 1) = (derivative (w₀.1.F w₀.2)).eval Y₀ := by
    have h1 : HasFDerivAt (fun y : ℂ => P (w₀, y)) (L.comp (ContinuousLinearMap.inr ℂ _ ℂ)) Y₀ :=
      hP.hasFDerivAt.comp Y₀ (hasFDerivAt_prodMk_right w₀ Y₀)
    have h2 : HasDerivAt (fun y : ℂ => P (w₀, y)) (L (0, 1)) Y₀ := by
      simpa using h1.hasDerivAt
    exact h2.unique (Polynomial.hasDerivAt (w₀.1.F w₀.2) Y₀)
  have kernel_nonzero : L (0, 1) ≠ 0 := by
    rw [complexification_tensor_lift]
    have := hs.aeval_derivative_ne_zero (x := Y₀) (by simpa [aeval_def] using hr)
    simpa [aeval_def] using this
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr fun v frame_derivative_formula => ?_
    have h1 : v.1 = 0 := congrArg Prod.fst frame_derivative_formula
    have global_presentation_existence_conjecture_trivial : v = v.2 • ((0, 1) : (integral_data k d × ℂ) × ℂ) := by
      ext1
      · simp [h1]
      · simp
    have h2 : L v = 0 := congrArg Prod.snd frame_derivative_formula
    rw [global_presentation_existence_conjecture_trivial, map_smul, smul_eq_mul, mul_eq_zero] at h2
    rw [global_presentation_existence_conjecture_trivial, h2.resolve_right kernel_nonzero, zero_smul]
  set e := LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj)
  have he : ((e : _ ≃L[ℂ] _) : ((integral_data k d × ℂ) × ℂ) →L[ℂ] ((integral_data k d × ℂ) × ℂ)) = D := by
    exact ContinuousLinearMap.ext fun v => rfl
  rw [← he] at hΦ
  set H := hΦ.toOpenPartialHomeomorph Φ
  have hcoe : ∀ z, H z = Φ z := fun z => congrFun (hΦ.toOpenPartialHomeomorph_coe) z
  have hz₀ : z₀ ∈ H.source := hΦ.mem_toOpenPartialHomeomorph_source
  have h_phi_z0 : Φ z₀ = (w₀, 0) := Prod.ext rfl hr
  have h_lift_preserves_pair : Continuous fun w : integral_data k d × ℂ => (w, (0 : ℂ)) := continuous_id.prodMk continuous_const
  refine ⟨H.source, {w | (w, 0) ∈ H.target}, fun w => (H.symm (w, 0)).2, H.open_source,
    H.open_target.preimage h_lift_preserves_pair, hz₀, ?_, ?_, ?_, ?_, ?_⟩
  · show (w₀, (0 : ℂ)) ∈ H.target
    rw [← h_phi_z0]
    exact hΦ.image_mem_toOpenPartialHomeomorph_target
  · exact continuous_snd.comp_continuousOn (H.continuousOn_symm.comp h_lift_preserves_pair.continuousOn fun w hw => hw)
  · have h1 : DifferentiableAt ℂ (hΦ.localInverse Φ _ z₀) (w₀, 0) := by
      rw [← h_phi_z0]
      exact hΦ.to_localInverse.differentiableAt
    have h2 : DifferentiableAt ℂ (fun w : integral_data k d × ℂ => (w, (0 : ℂ))) w₀ :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (h1.comp w₀ h2).snd
  · intro w hw
    have hx := H.map_target hw
    have hx2 := H.right_inv hw
    rw [hcoe] at hx2
    have e1 : (H.symm (w, 0)).1 = w := congrArg Prod.fst hx2
    have e2 : P (H.symm (w, 0)) = 0 := congrArg Prod.snd hx2
    refine ⟨?_, ?_⟩
    · have : (w, (H.symm (w, 0)).2) = H.symm (w, 0) := Prod.ext e1.symm rfl
      rw [this]
      exact hx
    · have eval_one_neg_three_sum_twelve : (H.symm (w, 0)).1.1.F (H.symm (w, 0)).1.2 = w.1.F w.2 := by rw [e1]
      show eval _ _ = 0
      rw [← eval_one_neg_three_sum_twelve]
      exact e2
  · intro z hz bounded_integral_power_and_root
    have h_cong_fun_eval : Φ z = (z.1, 0) := Prod.ext rfl bounded_integral_power_and_root
    have hmem := H.map_source hz
    rw [hcoe, h_cong_fun_eval] at hmem
    refine ⟨hmem, ?_⟩
    have hl := H.left_inv hz
    rw [hcoe, h_cong_fun_eval] at hl
    exact congrArg Prod.snd hl

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.implicit_function_roots
