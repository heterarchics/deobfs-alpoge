import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T]

private def translated_cocycle (c : T → T → ℝ) (t₀ b : T) (i j : G) : ℝ := cyclic_triplet_cost c b (i • t₀) (j • t₀)

private lemma translated_cocycle_bounded {c : T → T → ℝ} (hc : bounded_antisymmetric_cocycle c) (t₀ b : T) (i j : G) :
    |translated_cocycle c t₀ b i j| ≤ 1 :=
  (hc.bound _ _ _).trans (by norm_num)

private lemma translated_cocycle_antisymmetric {c : T → T → ℝ} (hc : bounded_antisymmetric_cocycle c) (t₀ b : T) (i j : G) :
    translated_cocycle c t₀ b i j = -translated_cocycle c t₀ b j i := by
  simp only [translated_cocycle, cyclic_triplet_cost]
  rw [hc.anti b (i • t₀), hc.anti (i • t₀) (j • t₀), hc.anti (j • t₀) b]
  ring

private lemma translated_cocycle_is_cocycle {c : T → T → ℝ} (hc : bounded_antisymmetric_cocycle c) (t₀ b : T) :
    negative_type_condition (translated_cocycle (G := G) c t₀ b) := by
  intro k x v fatou_component
  have hasFDeriv_re_of_hasDerivAt : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, fatou_component, Complex.zero_re]
  have hasFDeriv_im_of_hasDerivAt : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, fatou_component, Complex.zero_im]
  have e1 : ∑ i, ∑ j, c b (x i • t₀) * (v i).re * (v j).im = 0 := by
    simp [← Finset.mul_sum, hasFDeriv_im_of_hasDerivAt]
  have e2 : ∑ i, ∑ j, c (x j • t₀) b * (v i).re * (v j).im = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← Finset.mul_sum, hasFDeriv_re_of_hasDerivAt]
  have key : ∑ i, ∑ j, translated_cocycle c t₀ b (x i) (x j) * (v i).re * (v j).im =
      ∑ i, ∑ j, c (x i • t₀) (x j • t₀) * (v i).re * (v j).im := by
    simp only [translated_cocycle, cyclic_triplet_cost, add_mul, Finset.sum_add_distrib, e1, e2, zero_add, add_zero]
  rw [key]
  exact hc.change_of_variables_partition k (fun i => x i • t₀) v fatou_component

private lemma translated_cocycle_basepoint_change {c : T → T → ℝ} (hc : bounded_antisymmetric_cocycle c) (t₀ b b' : T) (i j : G) :
    translated_cocycle c t₀ b i j + (c (j • t₀) b' - c (j • t₀) b) - (c (i • t₀) b' - c (i • t₀) b) =
      translated_cocycle c t₀ b' i j := by
  simp only [translated_cocycle, cyclic_triplet_cost]
  rw [hc.anti b (i • t₀), hc.anti b' (i • t₀)]
  ring

private lemma translated_cocycle_left_translation {c : T → T → ℝ} (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (g : G) s t, c (g • s) (g • t) = c s t)
    (t₀ b : T) (g i j : G) : translated_cocycle c t₀ b (g * i) (g * j) = translated_cocycle c t₀ (g⁻¹ • b) i j := by
  have h1 := aeval_scaling_homogeneous_norm_and_integral_dependence g (g⁻¹ • b) (i • t₀)
  have h2 := aeval_scaling_homogeneous_norm_and_integral_dependence g (j • t₀) (g⁻¹ • b)
  rw [smul_inv_smul] at h1 h2
  simp only [translated_cocycle, cyclic_triplet_cost, mul_smul, h1, h2, aeval_scaling_homogeneous_norm_and_integral_dependence]

private lemma lap_congr_eventually_eq {f f' : ℂ → ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] f') : complex_laplacian_of_log_norm_sq f t = complex_laplacian_of_log_norm_sq f' t := by
  simp only [complex_laplacian_of_log_norm_sq, h.fderiv.fderiv_eq]

private lemma contlap_congr_eventually_eq {a a' : ℂ → ℂ →L[ℝ] ℝ} {t : ℂ} (h : a =ᶠ[𝓝 t] a') :
    antisymmetric_derivative_pairing a t = antisymmetric_derivative_pairing a' t := by
  simp only [antisymmetric_derivative_pairing, h.fderiv_eq]

section Data
variable {C : structure_with_polynomial_data X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}

private lemma poincare_section_properties (hL : order_one_dim_cover_property) (hD : one_dim_setup G C π c s L) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : local_section_condition (C.pull π) O τ) :
    cone_fibration_structure O (fun (g : G) t => s (g⁻¹ • τ t)) ∧ (∀ t ∈ O, ∃ g : G, s (g⁻¹ • τ t) ≠ 0) ∧
      ∀ t ∈ O, fiber_norm_sum π s (π (τ t)) = sum_of_squared_norms (fun (g : G) t => s (g⁻¹ • τ t)) t := by
  obtain ⟨-, -, -, -, h⟩ := hL X Z G C π hD.lift_to_QD hD.principal
  obtain ⟨-, -, -, weighted_monomial_function⟩ := h O τ hτ
  obtain ⟨hF, hsum⟩ := weighted_monomial_function s L hD.direction_sum_bound hD.cont
  refine ⟨hF, fun t ht => ?_, hsum⟩
  obtain ⟨sym_implies, hp⟩ := hτ.2.2 t ht
  obtain ⟨z, hz, hs⟩ := hD.alive (frame_point_map t) (π (τ t)) ⟨sym_implies, hp⟩
  obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z sym_implies hz
  exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩

omit [TopologicalSpace X] in
private lemma poincare_projection_identity {O : Set ℂ} {τ : ℂ → Z} (hτ : local_section_condition (C.pull π) O τ) {t : ℂ} (ht : t ∈ O) :
    C.p (π (τ t)) 0 = t :=
  congrFun (hτ.2.2 t ht).2 0

variable {t₀ : T} {u : Z → T → ℝ}

private lemma potential_shift_under_constant_offset (hL : order_one_dim_cover_property) (hC : order_condition_full) (hD : one_dim_setup G C π c s L)
    (hU : potential_function_properties_order_weight_and_properties G C π c s t₀ u) (z : Z) (b b' : T) (m : ℝ) (hz : π z ∈ C.Ω)
    (hm : ∀ t, c t b' = c t b + m) : u z b' = u z b + m := by
  obtain ⟨-, -, -, hex, -⟩ := hL X Z G C π hD.lift_to_QD hD.principal
  obtain ⟨O, τ, hτ, hO, h_nonvanish⟩ := hex z hz
  generalize C.p (π z) 0 = t at hO h_nonvanish
  subst h_nonvanish
  obtain ⟨hF, kernel_nonzero, h_sum_bound_8⟩ := poincare_section_properties hL hD hτ
  have h1 := ((hC G O _ hF kernel_nonzero).2.1 t hO).tsum_eq
  have hp : ∀ g : G, ‖s (g⁻¹ • τ t)‖ ^ 2 / fiber_norm_sum π s (π (τ t)) =
      normalized_squared_norm (fun (g : G) t => s (g⁻¹ • τ t)) t g := by
    intro g
    rw [h_sum_bound_8 t hO]
    rfl
  have hsub := hU.sub (τ t) b b' hz
  simp only [hm, add_sub_cancel_left, hp, tsum_mul_left, h1, mul_one] at hsub
  linarith

private def defect_continuous_linear_map (c : T → T → ℝ) (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) (τ : ℂ → Z) (b : T)
    (t : ℂ) : ℂ →L[ℝ] ℝ :=
  bilinear_form_derivative (translated_cocycle (G := G) c t₀ b) (normalized_squared_norm fun (g : G) t => s (g⁻¹ • τ t)) t -
    fderiv ℝ (fun w => u (τ w) b) t

private lemma defect_independent_of_basepoint (hL : order_one_dim_cover_property) (hC : order_condition_full) (hD : one_dim_setup G C π c s L)
    (hU : potential_function_properties_order_weight_and_properties G C π c s t₀ u) {O : Set ℂ} {τ : ℂ → Z} (hτ : local_section_condition (C.pull π) O τ) {t : ℂ}
    (ht : t ∈ O) (b b' : T) : defect_continuous_linear_map (G := G) c s t₀ u τ b' t = defect_continuous_linear_map (G := G) c s t₀ u τ b t := by
  obtain ⟨hF, kernel_nonzero, h_sum_bound_8⟩ := poincare_section_properties hL hD hτ
  set κ : G → ℝ := fun g => c (g • t₀) b' - c (g • t₀) b
  have hκ : ∀ g, |κ g| ≤ 1 / 2 + |c b' b| := by
    intro g
    have h1 := hD.w_bounded_cocycle.bound (g • t₀) b' b
    have h2 : κ g = cyclic_triplet_cost c (g • t₀) b' b - c b' b := by
      simp only [κ, cyclic_triplet_cost]
      rw [hD.w_bounded_cocycle.anti b (g • t₀)]
      ring
    rw [h2]
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨-, -, -, hconn⟩ := hC G O _ hF kernel_nonzero
  have hg := ((hconn _ (translated_cocycle_bounded hD.w_bounded_cocycle t₀ b)).2 t ht).2.1 κ _ hκ
  have add_order_eq_n : (fun i j => translated_cocycle c t₀ b i j + κ j - κ i) = translated_cocycle c t₀ b' := by
    funext i j
    exact translated_cocycle_basepoint_change hD.w_bounded_cocycle t₀ b b' i j
  rw [add_order_eq_n] at hg
  have h_sieve_weight : step_mean κ (normalized_squared_norm fun (g : G) t => s (g⁻¹ • τ t)) =ᶠ[𝓝 t] fun w => u (τ w) b' - u (τ w) b := by
    filter_upwards [hτ.1.mem_nhds ht] with w hw
    rw [hU.sub (τ w) b b' (hτ.2.2 w hw).1, h_sum_bound_8 w hw]
    rfl
  have hdu : ∀ b, DifferentiableAt ℝ (fun w => u (τ w) b) t := fun b =>
    ((hU.smooth O τ b hτ).differentiableOn (by norm_num)).differentiableAt (hτ.1.mem_nhds ht)
  simp only [defect_continuous_linear_map]
  rw [hg, h_sieve_weight.fderiv_eq, fderiv_fun_sub (hdu b') (hdu b)]
  abel

private lemma equivariant_cocycle_change_of_trivialization (hD : one_dim_setup G C π c s L) (hU : potential_function_properties_order_weight_and_properties G C π c s t₀ u) {O : Set ℂ}
    {τ τ' : ℂ → Z} (hτ : local_section_condition (C.pull π) O τ) {g : G} {t : ℂ} (ht : t ∈ O)
    (h : ∀ᶠ w in 𝓝 t, τ' w = g • τ w) (b : T) :
    defect_continuous_linear_map (G := G) c s t₀ u τ' b t = defect_continuous_linear_map (G := G) c s t₀ u τ (g⁻¹ • b) t := by
  have hf : ∀ w, τ' w = g • τ w → ∀ k : G, s (k⁻¹ • τ' w) = s ((g⁻¹ * k)⁻¹ • τ w) := by
    intro w hw k
    rw [hw, mul_inv_rev, inv_inv, mul_smul]
  have hp : ∀ w, τ' w = g • τ w → ∀ k : G, normalized_squared_norm (fun (k : G) t => s (k⁻¹ • τ' t)) w k =
      normalized_squared_norm (fun (k : G) t => s (k⁻¹ • τ t)) w (g⁻¹ * k) := by
    intro w hw k
    simp only [normalized_squared_norm, sum_of_squared_norms, hf w hw]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => ‖s (k⁻¹ • τ w)‖ ^ 2)
  have hconn : bilinear_form_derivative (translated_cocycle c t₀ b) (normalized_squared_norm fun (k : G) t => s (k⁻¹ • τ' t)) t =
      bilinear_form_derivative (translated_cocycle c t₀ (g⁻¹ • b)) (normalized_squared_norm fun (k : G) t => s (k⁻¹ • τ t)) t := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [h] with w hw
    simp only [hp t h.self_of_nhds, hp w hw]
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun j => ?_
    simp [translated_cocycle_left_translation hD.int_matrix_to_rat_smul]
  have hu : (fun w => u (τ' w) b) =ᶠ[𝓝 t] fun w => u (τ w) (g⁻¹ • b) := by
    filter_upwards [h, hτ.1.mem_nhds ht] with w hw h_w_bound
    have := hU.inv g (τ w) (g⁻¹ • b) (hτ.2.2 w h_w_bound).1
    rwa [smul_inv_smul, ← hw] at this
  simp only [defect_continuous_linear_map, hconn, hu.fderiv_eq]

end Data

theorem order_main_theorem_order_weight_and_properties_4 : order_prop_11_order_weight_and_properties_3 := by
  intro hL hC X Z G T _ _ _ _ _ C π c s L t₀ u hD hU
  classical
  let w : X → ℝ := fun x => Real.log (fiber_norm_sum π s x)
  let dual_vector_structure : X → (ℂ → Z) → Prop := fun x τ =>
    ∃ O, local_section_condition (C.pull π) O τ ∧ C.p x 0 ∈ O ∧ π (τ (C.p x 0)) = x
  let μ : X → ℝ := fun x =>
    if h : ∃ τ, dual_vector_structure x τ then complex_laplacian_of_log_norm_sq (fun t => w (π (h.choose t))) (C.p x 0) else 0
  let a : X → ℂ →L[ℝ] ℝ := fun x =>
    if h : ∃ τ, dual_vector_structure x τ then defect_continuous_linear_map (G := G) c s t₀ u h.choose t₀ (C.p x 0) else 0
  have key : ∀ O τ, local_section_condition (C.pull π) O τ → ∀ t ∈ O,
      μ (π (τ t)) = complex_laplacian_of_log_norm_sq (fun t => w (π (τ t))) t ∧ a (π (τ t)) = defect_continuous_linear_map (G := G) c s t₀ u τ t₀ t := by
    intro O τ hτ t ht
    have hx := poincare_projection_identity hτ ht
    have h : ∃ τ', dual_vector_structure (π (τ t)) τ' := ⟨τ, O, hτ, by rw [hx]; exact ht, by rw [hx]⟩
    obtain ⟨O', hτ', ht', hπ⟩ := h.choose_spec
    rw [hx] at ht' hπ
    obtain ⟨-, -, -, -, h_step⟩ := hL X Z G C π hD.lift_to_QD hD.principal
    obtain ⟨g, hg⟩ := ((h_step O' _ hτ').2.2.1 O τ t hτ ht' ht hπ.symm)
    refine ⟨?_, ?_⟩
    · simp only [μ, h, ↓reduceDIte, hx]
      refine lap_congr_eventually_eq ?_
      filter_upwards [hg] with v fatou_component
      rw [fatou_component, hD.principal.inv]
    · simp only [a, h, ↓reduceDIte, hx]
      rw [equivariant_cocycle_change_of_trivialization hD hU hτ' ht' hg, defect_independent_of_basepoint hL hC hD hU hτ' ht' t₀ (g⁻¹ • t₀)]
  refine ⟨μ, a, hU.inv, fun z b b' m hz hm => potential_shift_under_constant_offset hL hC hD hU z b b' m hz hm,
    fun O τ hτ => ?_⟩
  obtain ⟨hF, kernel_nonzero, h_sum_bound_8⟩ := poincare_section_properties hL hD hτ
  obtain ⟨nonvanishing_log_representation, -, -, hconn⟩ := hC G O _ hF kernel_nonzero
  set p := normalized_squared_norm fun (g : G) t => s (g⁻¹ • τ t)
  have hw : EqOn (fun t => w (π (τ t))) (fun t => Real.log (sum_of_squared_norms (fun (g : G) t => s (g⁻¹ • τ t)) t)) O :=
    fun t ht => by simp only [w, h_sum_bound_8 t ht]
  have hu : ∀ b, ContDiffOn ℝ 2 (fun t => u (τ t) b) O := fun b => hU.smooth O τ b hτ
  have hc0 := hconn _ (translated_cocycle_bounded hD.w_bounded_cocycle t₀ t₀)
  have group_convolution_form : ContDiffOn ℝ 1 (defect_continuous_linear_map (G := G) c s t₀ u τ t₀) O :=
    hc0.1.sub ((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num))
  refine ⟨nonvanishing_log_representation.congr hw, group_convolution_form.congr fun t ht => (key O τ hτ t ht).2,
    fun b => (hu b).of_le (by norm_num), fun t ht => ⟨(key O τ hτ t ht).1, ?_, fun b => ?_⟩⟩
  · have hessian_zero : complex_laplacian_of_log_norm_sq (fun t => w (π (τ t))) t = complex_laplacian_of_log_norm_sq (fun t => Real.log (sum_of_squared_norms (fun (g : G) t => s (g⁻¹ • τ t)) t)) t :=
      lap_congr_eventually_eq (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))
    have ha : antisymmetric_derivative_pairing (fun t => a (π (τ t))) t = antisymmetric_derivative_pairing (defect_continuous_linear_map (G := G) c s t₀ u τ t₀) t :=
      contlap_congr_eventually_eq (Filter.eventuallyEq_of_mem (hτ.1.mem_nhds ht) fun v fatou_component => (key O τ hτ v fatou_component).2)
    have hA : DifferentiableAt ℝ (bilinear_form_derivative (translated_cocycle (G := G) c t₀ t₀) p) t :=
      (hc0.1.differentiableOn one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hB : DifferentiableAt ℝ (fderiv ℝ fun w => u (τ w) t₀) t :=
      (((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hsymm := ((hu t₀).contDiffAt (hτ.1.mem_nhds ht)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have h_extra_46 : antisymmetric_derivative_pairing (defect_continuous_linear_map (G := G) c s t₀ u τ t₀) t = antisymmetric_derivative_pairing (bilinear_form_derivative (translated_cocycle (G := G) c t₀ t₀) p) t := by
      have : defect_continuous_linear_map (G := G) c s t₀ u τ t₀ = fun v => bilinear_form_derivative (translated_cocycle (G := G) c t₀ t₀) p v -
          fderiv ℝ (fun w => u (τ w) t₀) v := rfl
      rw [this, antisymmetric_derivative_pairing, fderiv_fun_sub hA hB]
      simp only [sub_apply, antisymmetric_derivative_pairing, hsymm 1 Complex.I]
      ring
    rw [(key O τ hτ t ht).1, ha, h_extra_46, hessian_zero]
    exact ((hc0.2 t ht).2.2 (translated_cocycle_antisymmetric hD.w_bounded_cocycle t₀ t₀) (translated_cocycle_is_cocycle hD.w_bounded_cocycle t₀ t₀))
  · rw [(key O τ hτ t ht).1, (key O τ hτ t ht).2, ← defect_independent_of_basepoint hL hC hD hU hτ ht t₀ b,
      lap_congr_eventually_eq (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))]
    have := ((hconn _ (translated_cocycle_bounded hD.w_bounded_cocycle t₀ b)).2 t ht).1
    simpa [defect_continuous_linear_map] using this

end bounded_height_framework.height_bound_conjectures_2.Order
