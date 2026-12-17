import Proofs.discriminant_height_main

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {X : Type} {n : ℕ}

private theorem identity_is_covering_map_on_cone_fundamental_theory [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := by
  intro x _
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun y => (⟨y.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

private theorem cover_has_partition_of_unity [TopologicalSpace X] (U : structure_with_polynomial_data X n) : U.degree_d_covering id 1 :=
  ⟨identity_is_covering_map_on_cone_fundamental_theory _, fun x _ => by simp⟩

private def cutoff_function (c : complex_vector_main_multivariable_approximation n) (r : ℝ) (ξ : complex_vector_main_multivariable_approximation n) : ℝ := min 1 (max 0 (3 - 2 * dist ξ c / r))

private theorem cutoff_function_continuous (c : complex_vector_main_multivariable_approximation n) (r : ℝ) : Continuous (cutoff_function c r) := by
  unfold cutoff_function; fun_prop

private theorem cutoff_function_nonneg (c : complex_vector_main_multivariable_approximation n) (r : ℝ) (ξ : complex_vector_main_multivariable_approximation n) : 0 ≤ cutoff_function c r ξ :=
  le_min zero_le_one (le_max_left _ _)

private theorem cutoff_function_le_one (c : complex_vector_main_multivariable_approximation n) (r : ℝ) (ξ : complex_vector_main_multivariable_approximation n) : cutoff_function c r ξ ≤ 1 := min_le_left _ _

private theorem smooth_transition_eq_one_small {c ξ : complex_vector_main_multivariable_approximation n} {r : ℝ} (hr : 0 < r) (h : dist ξ c ≤ r) : cutoff_function c r ξ = 1 := by
  have : 2 * dist ξ c / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem cutoff_function_eq_zero_far {c ξ : complex_vector_main_multivariable_approximation n} {r : ℝ} (hr : 0 < r) (h : 3 / 2 * r ≤ dist ξ c) :
    cutoff_function c r ξ = 0 := by
  have : 3 ≤ 2 * dist ξ c / r := by rw [le_div_iff₀ hr]; linarith
  unfold cutoff_function
  rw [max_eq_left (by linarith)]
  exact min_eq_right zero_le_one

open Classical in
private def local_data_structure_discriminant_height_main.tube_chart_extension (T : local_data_structure_discriminant_height_main X n) (F : X → ℝ) (x : X) : ℝ≥0∞ :=
  if x ∈ T.V.Ω ∧ T.ι (T.V.p x) = x then ENNReal.ofReal (cutoff_function T.c T.r (T.V.p x) * F x) else 0

variable [TopologicalSpace X]

private theorem local_data_structure_discriminant_height_main.tube_chart_extension_continuous (lintegral_tsum_ite_eq_change_of_vars : covering_basic_properties) (covering_implies_bound : covering_measure_properties) {U : structure_with_polynomial_data X n}
    {T : local_data_structure_discriminant_height_main X n} (hT : T.is_valid_path U) {F : X → ℝ} (hF : ContinuousOn F T.V.Ω) :
    ContinuousOn (T.tube_chart_extension F) T.V.Ω := by
  have h_affine_intertwine := hT.1
  have hr : 0 < T.r := hT.2.1
  have threshold_bound_2 := hT.2.2
  have sl_condition := lintegral_tsum_ite_eq_change_of_vars n X T.V h_affine_intertwine.1
  have hpc : ContinuousOn T.V.p T.V.Ω := sl_condition.1
  have hloc := sl_condition.2.2.2.1
  have : T2Space T.V.Ω := (covering_implies_bound n X T.V h_affine_intertwine.1).1.1
  intro x hx
  have hpx : ContinuousWithinAt T.V.p T.V.Ω x := hpc x hx
  by_cases hb : T.V.p x ∈ ball T.c (2 * T.r)
  · have hdom : T.V.p x ∈ T.base_preimage := ⟨hb, h_affine_intertwine.1.2.1 x hx⟩
    by_cases hι : T.ι (T.V.p x) = x
    · have aeval_height_bound_height_valuation_bounds : ∀ᶠ y in 𝓝[T.V.Ω] x, T.ι (T.V.p y) = y := by
        have := hloc T.base_preimage T.ι threshold_bound_2 (T.V.p x) hdom
        rwa [hι] at this
      have hcont : ContinuousWithinAt (fun y => ENNReal.ofReal (cutoff_function T.c T.r (T.V.p y) * F y)) T.V.Ω x :=
        ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (((cutoff_function_continuous T.c T.r).continuousAt.comp_continuousWithinAt hpx).mul (hF x hx))
      refine hcont.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [aeval_height_bound_height_valuation_bounds, self_mem_nhdsWithin] with y hy h_y_in_omega
        simp [local_data_structure_discriminant_height_main.tube_chart_extension, hy, h_y_in_omega]
      · simp [local_data_structure_discriminant_height_main.tube_chart_extension, hι, hx]
    · have hx' : T.ι (T.V.p x) ∈ T.V.Ω := (threshold_bound_2.2.2 _ hdom).1
      have hdisj : Disjoint (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        have kernel_nonzero : (⟨x, hx⟩ : T.V.Ω) ≠ ⟨T.ι (T.V.p x), hx'⟩ := fun h => hι (congrArg Subtype.val h).symm
        have := (Filter.disjoint_map Subtype.val_injective).2 (disjoint_nhds_nhds.2 kernel_nonzero)
        rwa [map_nhds_subtype_val, map_nhds_subtype_val] at this
      have h_vanishing_nhds : T.base_preimage ∈ 𝓝 (T.V.p x) := threshold_bound_2.1.mem_nhds hdom
      have htend : Tendsto (fun y => T.ι (T.V.p y)) (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((threshold_bound_2.2.1.continuousAt h_vanishing_nhds).tendsto).comp hpx
        · filter_upwards [hpx h_vanishing_nhds] with y hy
          exact (threshold_bound_2.2.2 _ hy).1
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hdisj
      have aeval_height_bound_height_valuation_bounds : ∀ᶠ y in 𝓝[T.V.Ω] x, T.tube_chart_extension F y = 0 := by
        filter_upwards [hA, htend hB] with y hyA h_choose_4
        have kernel_nonzero : T.ι (T.V.p y) ≠ y := fun h => hAB.ne_of_mem hyA h_choose_4 h.symm
        simp [local_data_structure_discriminant_height_main.tube_chart_extension, kernel_nonzero]
      have h0 : T.tube_chart_extension F x = 0 := by simp [local_data_structure_discriminant_height_main.tube_chart_extension, hι]
      exact continuousWithinAt_const.congr_of_eventuallyEq aeval_height_bound_height_valuation_bounds h0
  · have hopen : IsOpen {ξ : complex_vector_main_multivariable_approximation n | 3 / 2 * T.r < dist ξ T.c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hmem : T.V.p x ∈ {ξ : complex_vector_main_multivariable_approximation n | 3 / 2 * T.r < dist ξ T.c} := by
      simp only [mem_ball, not_lt] at hb
      show 3 / 2 * T.r < dist (T.V.p x) T.c
      linarith
    have aeval_height_bound_height_valuation_bounds : ∀ᶠ y in 𝓝[T.V.Ω] x, T.tube_chart_extension F y = 0 := by
      filter_upwards [hpx (hopen.mem_nhds hmem)] with y hy
      simp [local_data_structure_discriminant_height_main.tube_chart_extension, cutoff_function_eq_zero_far hr (le_of_lt hy)]
    have h0 : T.tube_chart_extension F x = 0 := by simp [local_data_structure_discriminant_height_main.tube_chart_extension, cutoff_function_eq_zero_far hr (le_of_lt hmem)]
    exact continuousWithinAt_const.congr_of_eventuallyEq aeval_height_bound_height_valuation_bounds h0

omit [TopologicalSpace X] in
private theorem local_data_structure_discriminant_height_main.tube_chart_integral_inequality {T : local_data_structure_discriminant_height_main X n}
    (hΔ : ∀ x ∈ T.V.Ω, MvPolynomial.eval (T.V.p x) T.V.Δ ≠ 0) (hr : 0 < T.r) (F : X → ℝ) :
    T.V.top_val (T.tube_chart_extension F) ≤ ∫⁻ ζ in T.base_preimage, ENNReal.ofReal (F (T.ι ζ)) := by
  refine le_trans (lintegral_mono fun ξ => ?_) (lintegral_indicator_le _ _)
  have key : ∀ x : T.V.fiber_of_p ξ, T.tube_chart_extension F x ≠ 0 →
      T.ι ξ = x.1 ∧ T.tube_chart_extension F x ≤ T.base_preimage.indicator (fun ζ => ENNReal.ofReal (F (T.ι ζ))) ξ := by
    intro x hx
    have h_sub_eq : x.1 ∈ T.V.Ω := x.2.1
    have hpx : T.V.p x.1 = ξ := x.2.2
    unfold local_data_structure_discriminant_height_main.tube_chart_extension at hx ⊢
    split_ifs at hx ⊢ with hc
    · rw [hpx] at hc hx ⊢
      have h_k_g_snd : cutoff_function T.c T.r ξ ≠ 0 := fun h => hx (by rw [h, zero_mul, ENNReal.ofReal_zero])
      have hlt : dist ξ T.c < 3 / 2 * T.r := by
        by_contra h
        exact h_k_g_snd (cutoff_function_eq_zero_far hr (not_lt.1 h))
      have hdom : ξ ∈ T.base_preimage := ⟨mem_ball.2 (by linarith), hpx ▸ hΔ x.1 h_sub_eq⟩
      refine ⟨hc.2, ?_⟩
      rw [indicator_of_mem hdom, hc.2, ENNReal.ofReal_mul (cutoff_function_nonneg _ _ _)]
      exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 (cutoff_function_le_one _ _ _))
    · exact absurd rfl hx
  by_cases h : ∃ x : T.V.fiber_of_p ξ, T.tube_chart_extension F x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    rw [tsum_eq_single x₀ fun x hx => by
      by_contra h'
      exact hx (Subtype.ext ((key x h').1.symm.trans (key x₀ hx₀).1))]
    exact (key x₀ hx₀).2
  · push Not at h
    simp [h]

private theorem local_data_structure_discriminant_height_main.tube_chart_extension_finite_integral (f_is_additive : entropy_admissibility) {U : structure_with_polynomial_data X n} {T : local_data_structure_discriminant_height_main X n} (hU : U.connected_branch_chart)
    (hT : T.is_valid_path U) {G : X → ℝ} (hG : ContinuousOn G U.Ω)
    (hfin : ∫⁻ ζ in T.base_preimage, ENNReal.ofReal (G (T.ι ζ) / ‖T.J (T.ι ζ)‖ ^ 2) < ⊤) :
    U.top_val (T.tube_chart_extension G) < ⊤ := by
  have h_affine_intertwine := hT.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, sym_implies, -⟩ := h_affine_intertwine.2.2.1
    rw [sym_implies]
    exact fun x hx => hx.1
  have j_squared_eq_neg_one : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := h_affine_intertwine.2.2.2.2.2.1
  have height_sum_bound_3 : ContinuousOn T.J T.V.Ω := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X T.V h_affine_intertwine.1).2.2.2.2.2.1 T.J h_affine_intertwine.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => G x / ‖T.J x‖ ^ 2) T.V.Ω :=
    (hG.mono hVU).div (height_sum_bound_3.norm.pow 2) fun x hx => pow_ne_zero _ (norm_ne_zero_iff.2 (j_squared_eq_neg_one x hx))
  have hcont := T.tube_chart_extension_continuous f_is_additive.lintegral_tsum_ite_eq_change_of_vars f_is_additive.mass hT hF
  have key := ((f_is_additive.change n X U T.V T.J hU h_affine_intertwine).2.2.2 X id 1 (cover_has_partition_of_unity U)).2.2.2.1 _ hcont
  have heq : (fun x => ‖T.J (id x)‖ₑ ^ 2 * T.tube_chart_extension (fun x => G x / ‖T.J x‖ ^ 2) x) = T.tube_chart_extension G := by
    funext x
    unfold local_data_structure_discriminant_height_main.tube_chart_extension
    split_ifs with h
    · have left_kernel_of_one_minus_eps := j_squared_eq_neg_one x h.1
      rw [id, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · exact mul_zero _
  calc U.top_val (T.tube_chart_extension G) = (U.pull id).top_val _ := by rw [← heq]; rfl
    _ = T.V.top_val (T.tube_chart_extension fun x => G x / ‖T.J x‖ ^ 2)    := key.symm
    _ ≤ _ := T.tube_chart_integral_inequality (fun x hx => h_affine_intertwine.1.2.1 x           hx) hT.2.1 _
    _ < ⊤ := hfin

private theorem measurable_countable_sum (covering_implies_bound : covering_measure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart)
    {g : X → ℝ≥0∞} {W : Set X} (hW : ∀ x ∈ W, W ∈ 𝓝[U.Ω] x) (hg : ContinuousOn g W)
    (h0 : ∀ x ∈ U.Ω, x ∉ W → g x = 0) : Measurable fun ξ => ∑' x : U.fiber_of_p ξ, g x := by
  classical
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (covering_implies_bound n X U hU).1.2.2.2
  refine (hμ g ?_).1
  have hW' : IsOpen (Subtype.val ⁻¹' W : Set U.Ω) := isOpen_iff_mem_nhds.2 fun y hy => by
    have := hW y.1 hy
    rwa [← map_nhds_subtype_val] at this
  have : U.Ω.domRestrict g = (Subtype.val ⁻¹' W : Set U.Ω).piecewise (U.Ω.domRestrict g) 0 := by
    funext y
    by_cases hy : y.1 ∈ W
    · simp [Set.piecewise, hy]
    · simp [Set.piecewise, hy, h0 y.1 y.2 hy]
  rw [this]
  exact ContinuousOn.measurable_piecewise (hg.comp continuous_subtype_val.continuousOn fun y hy => hy)
    continuousOn_const hW'.measurableSet

theorem covering_implies_opaque_conclusion : covering_implies_opaque := by
  intro f_is_additive common n N X _ U T G hU hcov hG hfin
  have h_main_implication_4 := hcov.1
  have hfinite : ∀ γ, U.top_val ((T γ).tube_chart_extension G) < ⊤ := fun γ =>
    (T γ).tube_chart_extension_finite_integral f_is_additive hU (h_main_implication_4 γ) hG (hfin γ)
  have h_common_result := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (h_main_implication_4 γ).1
  have hmeas : ∀ γ, Measurable fun ξ => ∑' x : U.fiber_of_p ξ, (T γ).tube_chart_extension G x := by
    intro γ
    have h_affine_intertwine := (h_main_implication_4 γ).1
    have hVU : (T γ).V.Ω ⊆ U.Ω := by
      obtain ⟨h, -, sym_implies, -⟩ := h_affine_intertwine.2.2.1
      rw [sym_implies]
      exact fun x hx => hx.1
    refine measurable_countable_sum f_is_additive.mass hU.1 (h_common_result.2.1 γ)
      ((T γ).tube_chart_extension_continuous f_is_additive.lintegral_tsum_ite_eq_change_of_vars f_is_additive.mass (h_main_implication_4 γ) (hG.mono hVU)) fun x _ hx => ?_
    simp [local_data_structure_discriminant_height_main.tube_chart_extension, hx]
  have hae : ∀ᵐ ξ, ξ ∉ U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (T γ).V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 h_common_result.1
  calc U.top_val (fun x => ENNReal.ofReal (G x))
      ≤ ∫⁻ ξ, ∑ γ, ∑' x : U.fiber_of_p ξ, (T γ).tube_chart_extension G x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [← Summable.tsum_finsetSum fun γ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun x => ?_
        have hx : x.1 ∈ U.Ω := x.2.1
        have cubic_diophantine_bound_for_helper_fn : ∀ γ, x.1 ∈ (T γ).V.Ω := by
          intro γ
          by_contra h
          exact hξ ⟨x.1, ⟨hx, γ, h⟩, x.2.2⟩
        obtain ⟨γ, hball, hι⟩ := hcov.2 x.1 hx cubic_diophantine_bound_for_helper_fn
        have hγ : (T γ).tube_chart_extension G x = ENNReal.ofReal (G x) := by
          simp only [local_data_structure_discriminant_height_main.tube_chart_extension, cubic_diophantine_bound_for_helper_fn γ, hι, and_self, ite_true]
          rw [smooth_transition_eq_one_small (h_main_implication_4 γ).2.1 (mem_ball.1 hball).le, one_mul]
        rw [← hγ]
        exact Finset.single_le_sum (f := fun γ => (T γ).tube_chart_extension G x) (fun _ _ => bot_le)
          (Finset.mem_univ γ)
    _ = ∑ γ, U.top_val ((T γ).tube_chart_extension G) := lintegral_finsetSum _ fun γ _ => hmeas γ
    _ < ⊤ := ENNReal.sum_lt_top.2 fun γ _ => hfinite γ

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
