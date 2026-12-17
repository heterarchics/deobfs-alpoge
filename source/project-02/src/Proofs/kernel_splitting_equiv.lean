import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace main_result_149

variable {N r n : ℕ}

theorem tensor_mul_bijective (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (frame_derivative_formula : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) : Function.Bijective (A.prod B) := by
  choose v frame_derivative_formula using frame_derivative_formula
  have hs : Function.Surjective (A.prod B) := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hA a
    refine ⟨x + ∑ i, (b i - B x i) • v i, ?_⟩
    have h1 : A (x + ∑ i, (b i - B x i) • v i) = a := by simp [map_sum, (frame_derivative_formula _).1, hx]
    have h2 : B (x + ∑ i, (b i - B x i) • v i) = b := by
      ext j
      simp [map_sum, (frame_derivative_formula _).2, Finset.sum_apply, Pi.single_apply]
    simp [h1, h2]
  refine ⟨?_, hs⟩
  have hr : Module.finrank ℂ (Fin N → ℂ) = Module.finrank ℂ ((Fin r → ℂ) × (Fin n → ℂ)) := by
    simp [Module.finrank_prod, hrn]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _))).mpr hs

theorem lift_equiv_unique (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (frame_derivative_formula : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) :
    ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = A.prod B := by
  refine ⟨(LinearEquiv.ofBijective ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _)
    (tensor_mul_bijective A B hrn hA frame_derivative_formula)).toContinuousLinearEquiv, ?_⟩
  ext x : 1
  rfl

end main_result_149

theorem main_result_149 : implicit_function_theorem_schanuel_main := by
  intro N r n F ζ y₀ W₀ hrn h_min_model hy₀ hF hζ hsurj frame_derivative_formula
  obtain ⟨Φ, mobius_periodicity_diff⟩ : ∃ Φ : (Fin N → ℂ) → (Fin r → ℂ) × (Fin n → ℂ), Φ = fun y => (F y, ζ y) :=
    ⟨_, rfl⟩
  have h_phi_decomp : ∀ y, Φ y = (F y, ζ y) := fun y => by rw [mobius_periodicity_diff]
  have h_eval_sub_zero : ContDiffOn ℂ 1 Φ W₀ := mobius_periodicity_diff ▸ hF.prodMk hζ
  have cont_diff_at_phi : ∀ y ∈ W₀, ContDiffAt ℂ 1 Φ y := fun y hy => h_eval_sub_zero.contDiffAt (h_min_model.mem_nhds hy)
  have h_mem_tangent_cone : ∀ y ∈ W₀, fderiv ℂ Φ y = (fderiv ℂ F y).prod (fderiv ℂ ζ y) := fun y hy => by
    rw [mobius_periodicity_diff]
    exact DifferentiableAt.fderiv_prodMk
      ((hF.contDiffAt (h_min_model.mem_nhds hy)).differentiableAt one_ne_zero)
      ((hζ.contDiffAt (h_min_model.mem_nhds hy)).differentiableAt one_ne_zero)
  obtain ⟨Φ', diagonalize_cover_result⟩ : ∃ Φ' : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (Φ' : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ y₀ := by
    rw [h_mem_tangent_cone y₀ hy₀]
    exact main_result_149.lift_equiv_unique _ _ hrn hsurj frame_derivative_formula
  have phi_zero : HasFDerivAt Φ (Φ' : (Fin N → ℂ) →L[ℂ] _) y₀ := by
    rw [diagonalize_cover_result]
    exact ((cont_diff_at_phi y₀ hy₀).differentiableAt one_ne_zero).hasFDerivAt
  set e := (cont_diff_at_phi y₀ hy₀).toOpenPartialHomeomorph Φ phi_zero one_ne_zero with e_def
  have he : (e : (Fin N → ℂ) → _) = Φ := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  set W := e.source ∩ (W₀ ∩ fderiv ℂ Φ ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap
      (M₁ := Fin N → ℂ) (M₂ := (Fin r → ℂ) × (Fin n → ℂ)) (σ₁₂ := RingHom.id ℂ))) with h_weight_def
  have h_is_open_w : IsOpen W := e.open_source.inter
    ((h_eval_sub_zero.continuousOn_fderiv_of_isOpen h_min_model le_rfl).isOpen_inter_preimage h_min_model
      ContinuousLinearEquiv.isOpen)
  set U := (fun w : Fin n → ℂ => ((0 : Fin r → ℂ), w)) ⁻¹' (e.target ∩ e.symm ⁻¹' W)
    with h_set_def_2
  have hUo : IsOpen U :=
    (e.isOpen_inter_preimage_symm h_is_open_w).preimage (continuous_const.prodMk continuous_id)
  have hfd : ∀ w ∈ U, ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ (e.symm (0, w)) ∧
      HasFDerivAt e (E : (Fin N → ℂ) →L[ℂ] _) (e.symm (0, w)) := by
    intro w hw
    obtain ⟨E, hE⟩ := hw.2.2.2
    refine ⟨E, hE, ?_⟩
    rw [he, hE]
    exact ((cont_diff_at_phi _ hw.2.2.1).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨U, W, fun w => e.symm (0, w), hUo, h_is_open_w,
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hy₀, Φ', diagonalize_cover_result⟩,
    fun y hy => hy.2.1, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨E, -, hE⟩ := hfd w hw
    have hc : ContDiffAt ℂ 1 e (e.symm (0, w)) := by rw [he]; exact cont_diff_at_phi _ hw.2.2.1
    exact ((e.contDiffAt_symm hw.1 hE hc).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro y hy pair_weight_measure_pos
    have h_vanishing_6 : e y = (0, ζ y) := by rw [he, h_phi_decomp, pair_weight_measure_pos]
    refine ⟨ζ y, ?_, ?_⟩
    · show (0, ζ y) ∈ e.target ∧ e.symm (0, ζ y) ∈ W
      rw [← h_vanishing_6, e.left_inv hy.1]
      exact ⟨e.map_source hy.1, hy⟩
    · show e.symm (0, ζ y) = y
      rw [← h_vanishing_6, e.left_inv hy.1]
  · intro w hw
    have h1 := e.right_inv hw.1
    rw [he, h_phi_decomp] at h1
    obtain ⟨h_one_mem_2, snd_eq_x⟩ := Prod.mk.inj h1
    refine ⟨hw.2, h_one_mem_2, snd_eq_x, ?_⟩
    intro u v h_f h_v_zeta_eq_one
    obtain ⟨E, h_exists_13, hE⟩ := hfd w hw
    have hψ : HasFDerivAt (fun w : Fin n → ℂ => e.symm (0, w))
        ((E.symm : ((Fin r → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin N → ℂ)).comp
          ((0 : (Fin n → ℂ) →L[ℂ] (Fin r → ℂ)).prod (ContinuousLinearMap.id ℂ _))) w :=
      (e.hasFDerivAt_symm hw.1 hE).comp w ((hasFDerivAt_const 0 w).prodMk (hasFDerivAt_id w))
    rw [hψ.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have h_eval_eq_15 : E v = (E : (Fin N → ℂ) →L[ℂ] _) v := rfl
    rw [h_eval_eq_15, h_exists_13, h_mem_tangent_cone _ hw.2.2.1, ContinuousLinearMap.prod_apply, h_f, h_v_zeta_eq_one]

end bounded_height_framework.schanuel_main
