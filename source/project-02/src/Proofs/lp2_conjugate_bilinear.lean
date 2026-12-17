import Proofs.order_weight_cocycle_props

noncomputable section

open Complex Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {ι : Type}

private theorem lp2_finite_sum_product_bound (x y : lp (fun _ : ι => ℂ) 2) (s : Finset ι) :
    ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ ‖x‖ * ‖y‖ := by
  have hx := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
  have hy := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx hy
  calc ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ √(∑ i ∈ s, ‖x i‖ ^ 2) * √(∑ i ∈ s, ‖y i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ √(‖x‖ ^ 2) * √(‖y‖ ^ 2) := by gcongr
    _ = ‖x‖ * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem conjugate_product_real_part_is_l1 (x y : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun i => (starRingEnd ℂ (x i) * y i).re) 1 := by
  have hs : Summable fun i => ‖x i‖ * ‖y i‖ :=
    summable_of_sum_le (fun i => by positivity) (lp2_finite_sum_product_bound x y)
  refine (memℓp_gen_iff (by norm_num)).2 ?_
  refine hs.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private def lp2_conjugate_bilinear_map :
    lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 1 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ⟨_, conjugate_product_real_part_is_l1 x y⟩)
      (fun x₁ x₂ y => lp.ext <| funext fun i => by simp [add_mul]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_assoc])
      (fun x y₁ y₂ => lp.ext <| funext fun i => by simp [mul_add]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_left_comm]))
    1 fun x y => by
      refine lp.norm_le_of_forall_sum_le (p := 1) (by norm_num) (by positivity) fun s => ?_
      simp only [ENNReal.toReal_one, Real.rpow_one, one_mul]
      refine (Finset.sum_le_sum fun i _ => ?_).trans (lp2_finite_sum_product_bound x y s)
      simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private theorem lp2_conjugate_bilinear_map_apply (x y : lp (fun _ : ι => ℂ) 2) (i : ι) :
    lp2_conjugate_bilinear_map x y i = (starRingEnd ℂ (x i) * y i).re := rfl

private def normalized_conjugate_self_product (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) : lp (fun _ : ι => ℝ) 1 :=
  (‖Φ w‖ ^ 2)⁻¹ • lp2_conjugate_bilinear_map (Φ w) (Φ w)

private theorem normalized_conjugate_self_product_apply (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) (i : ι) :
    normalized_conjugate_self_product Φ w i = ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := by
  rw [normalized_conjugate_self_product, lp.coeFn_smul, Pi.smul_apply, lp2_conjugate_bilinear_map_apply, Complex.conj_mul', smul_eq_mul,
    mul_comm]
  norm_cast

private theorem fderiv_normalized_conjugate_self_product (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) (v : ℂ) (i : ι) :
    fderiv ℝ (normalized_conjugate_self_product Φ) t v i = 2 / ‖Φ t‖ ^ 2 *
      (v * (starRingEnd ℂ (Φ t i) * (D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i))).re := by
  have diagonalize_cover_result : HasFDerivAt Φ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) D).restrictScalars ℝ) t :=
    hΦ.hasFDerivAt.restrictScalars ℝ
  have hF := diagonalize_cover_result.norm_sq
  have h_nonvanishing_20 : ‖Φ t‖ ^ 2 ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv h_nonvanishing_20).comp_hasFDerivAt t hF
  have hP : HasFDerivAt (normalized_conjugate_self_product Φ) _ t :=
    hinv.smul ((lp2_conjugate_bilinear_map.hasFDerivAt.comp t diagonalize_cover_result).clm_apply diagonalize_cover_result)
  have hi := (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i).hasFDerivAt.comp t hP
  have h_phi_y : HasDerivAt (fun w => Φ w i) (D i) t :=
    (lp.evalCLM ℂ (E := fun _ : ι => ℂ) (p := 2) i).hasFDerivAt.comp_hasDerivAt t hΦ
  have hq := (h_phi_y.hasFDerivAt.restrictScalars ℝ).norm_sq.mul hinv
  have h_sum_elim_eq_2 : (⇑(lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) ∘ normalized_conjugate_self_product Φ) =
      fun w => ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := funext fun w => normalized_conjugate_self_product_apply Φ w i
  rw [h_sum_elim_eq_2] at hi
  have key := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hi.unique hq)
  change (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) (fderiv ℝ (normalized_conjugate_self_product Φ) t v) = _
  rw [hP.fderiv]
  refine key.trans ?_
  have opaque_X_property_from_group_data : inner ℝ (Φ t) (v • D) = (v * inner ℂ (Φ t) D).re := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← inner_smul_right]
    exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) _ _).symm
  set F := ‖Φ t‖ ^ 2 with h_theta_zero_linear
  simp
  rw [opaque_X_property_from_group_data, ← h_theta_zero_linear]
  generalize inner ℂ (Φ t) D = μ
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  field_simp
  ring

private theorem sum_fderiv_squared_bound (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) {L : ℝ}
    (hL : L * ‖Φ t‖ ^ 2 = 4 * ‖D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t‖ ^ 2)
    (A : Finset ι) :
    (∑ i ∈ A, ‖(⟨fderiv ℝ (normalized_conjugate_self_product Φ) t 1 i, fderiv ℝ (normalized_conjugate_self_product Φ) t I i⟩ : ℂ)‖) ^ 2 ≤ L := by
  have hF : 0 < ‖Φ t‖ := norm_pos_iff.2 h0
  have hgi : ∀ i, (D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t) i =
      D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i := fun i => rfl
  set g := D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t with hg
  have log_height_bound : ∀ i, ‖(⟨fderiv ℝ (normalized_conjugate_self_product Φ) t 1 i, fderiv ℝ (normalized_conjugate_self_product Φ) t I i⟩ : ℂ)‖ =
      2 / ‖Φ t‖ ^ 2 * (‖Φ t i‖ * ‖g i‖) := by
    intro i
    rw [fderiv_normalized_conjugate_self_product Φ hΦ h0, fderiv_normalized_conjugate_self_product Φ hΦ h0, ← hgi]
    have hc : ‖starRingEnd ℂ (Φ t i) * g i‖ = ‖Φ t i‖ * ‖g i‖ := by
      rw [norm_mul, Complex.norm_conj]
    rw [← hc]
    generalize starRingEnd ℂ (Φ t i) * g i = c
    have hs : (0 : ℝ) ≤ 2 / ‖Φ t‖ ^ 2 := by positivity
    generalize 2 / ‖Φ t‖ ^ 2 = s at hs ⊢
    have eval2_homogeneous_scaling_compatible_embedding_lifting : (⟨s * (1 * c).re, s * (I * c).re⟩ : ℂ) = (s : ℂ) * starRingEnd ℂ c := by
      apply Complex.ext <;> simp
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hs]
  have hsum : ∑ i ∈ A, ‖(⟨fderiv ℝ (normalized_conjugate_self_product Φ) t 1 i, fderiv ℝ (normalized_conjugate_self_product Φ) t I i⟩ : ℂ)‖ ≤
      2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖) := by
    rw [Finset.sum_congr rfl fun i _ => log_height_bound i, ← Finset.mul_sum]
    gcongr
    exact lp2_finite_sum_product_bound _ _ A
  have hnn : 0 ≤ ∑ i ∈ A, ‖(⟨fderiv ℝ (normalized_conjugate_self_product Φ) t 1 i, fderiv ℝ (normalized_conjugate_self_product Φ) t I i⟩ : ℂ)‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  calc _ ≤ (2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖)) ^ 2 := pow_le_pow_left₀ hnn hsum 2
    _ = 4 * ‖g‖ ^ 2 / ‖Φ t‖ ^ 2 := by field_simp; ring
    _ = L := by rw [← hL]; field_simp

theorem holomorphic_lifting_log_norm_order_result : order_prop_10_order_weight_and_properties_2 := by
  intro h_bilinear_bound_3 hLog ι O f hf hz
  obtain ⟨Φ, h_nat_degree_le, hΦ⟩ := h_bilinear_bound_3 ι O f hf
  have hO : IsOpen O := hf.1
  have kernel_nonzero : ∀ t ∈ O, Φ t ≠ 0 := by
    intro t ht h
    obtain ⟨i, hi⟩ := hz t ht
    exact hi (by rw [← (hΦ t ht).1 i, h]; rfl)
  have hpos : ∀ t ∈ O, ‖Φ t‖ ^ 2 ≠ 0 := fun t ht => by
    have := norm_pos_iff.2 (kernel_nonzero t ht)
    positivity
  have hsq : ∀ t ∈ O, sum_of_squared_norms f t = ‖Φ t‖ ^ 2 := fun t ht => (hΦ t ht).2.symm
  have forall_degree_cond : ContDiffOn ℝ 2 Φ O := (h_nat_degree_le.contDiffOn hO).restrict_scalars ℝ
  have hFc : ContDiffOn ℝ 2 (fun w => ‖Φ w‖ ^ 2) O := (contDiff_norm_sq ℝ).comp_contDiffOn forall_degree_cond
  have nonvanishing_log_representation : ContDiffOn ℝ 2 (fun t => Real.log (sum_of_squared_norms f t)) O :=
    (hFc.log hpos).congr fun t ht => by simp only [hsq t ht]
  refine ⟨nonvanishing_log_representation, normalized_conjugate_self_product Φ, ?_, fun t ht => ⟨fun i => ?_, ?_, fun A => ?_⟩⟩
  · exact (hFc.inv hpos).smul ((lp2_conjugate_bilinear_map.contDiff.comp_contDiffOn forall_degree_cond).clm_apply forall_degree_cond)
  · rw [normalized_conjugate_self_product_apply, normalized_squared_norm, hsq t ht, (hΦ t ht).1 i, div_eq_mul_inv]
  · have hs := lp.hasSum_norm (p := 2) (by norm_num) (Φ t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
    have hs' := hs.div_const (‖Φ t‖ ^ 2)
    rw [div_self (hpos t ht)] at hs'
    convert hs' using 1
    funext i
    rw [normalized_squared_norm, hsq t ht, (hΦ t ht).1 i]
  · have homogeneous_form_eval_diophantine_approximation_main_2 : (fun w => Real.log (sum_of_squared_norms f w)) =ᶠ[𝓝 t] fun w => Real.log (‖Φ w‖ ^ 2) :=
      Filter.eventually_of_mem (hO.mem_nhds ht) fun w hw => by simp only [hsq w hw]
    have hessian_zero : weighted_graph_laplacian (fun w => Real.log (sum_of_squared_norms f w)) t = weighted_graph_laplacian (fun w => Real.log (‖Φ w‖ ^ 2)) t := by
      simp only [weighted_graph_laplacian, homogeneous_form_eval_diophantine_approximation_main_2.fderiv.fderiv_eq]
    rw [hessian_zero]
    exact sum_fderiv_squared_bound Φ
      (h_nat_degree_le.differentiableAt (hO.mem_nhds ht)).hasDerivAt (kernel_nonzero t ht)
      (hLog _ Φ t (h_nat_degree_le.analyticAt (hO.mem_nhds ht)) (kernel_nonzero t ht)).2 A

end bounded_height_framework.height_bound_conjectures_2.Order
