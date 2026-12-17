module
public import Proofs.antisymmetrizer_kernel
public import Proofs.fourier_theta_transform
public import Proofs.fourier_transform_zmod

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open Filter Topology Function
open scoped Manifold ComplexConjugate

private lemma iterated_swap_dslope_equals_coefficient {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (l : ℕ) :
    (swap dslope c)^[l] f c = iteratedDeriv l f c / l.factorial := by
  obtain ⟨P, r, hP⟩ := hf
  rw [← (HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope l ⟨r, hP⟩).coeff_zero 1,
    ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
    iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 l, nsmul_eq_mul,
    FormalMultilinearSeries.coeff]
  have : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  field_simp
  rfl

private lemma vanishing_derivatives_factorization {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ)
    (h : ∀ l < k, iteratedDeriv l f c = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c = iteratedDeriv k f c / k.factorial ∧
      ∀ z, f z = (z - c) ^ k * g z := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨(swap dslope c)^[k] f, ⟨_, hP.has_fpower_series_iterate_dslope_fslope k⟩,
    iterated_swap_dslope_equals_coefficient ⟨P, hP⟩ k, fun z => ?_⟩
  refine (pow_sub_smul_iterate_dslope_of_zero k (fun l hl => ?_) z).symm
  rw [iterated_swap_dslope_equals_coefficient ⟨P, hP⟩ l, h l hl, zero_div]

private lemma continuous_agreement_on_punctured_nhood {f g : ℂ → ℂ} {c : ℂ} (hf : ContinuousAt f c)
    (hg : ContinuousAt g c) (h : f =ᶠ[𝓝[≠] c] g) : f c = g c :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h

private lemma mdiff_implies_analytic_on_upper_half_plane {f : ℍ → ℂ} (hf : MDiff f) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) c :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hc)

private lemma punctured_nhood_preserves_positive_im {c : ℂ} (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, 0 < z.im :=
  nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hc)

private lemma analytic_nonvanishing_nearby {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.im}) {w : ℂ} (hw : 0 < w.im) (hfw : f w ≠ 0) {c : ℂ}
    (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
  by_contra h
  rw [not_eventually] at h
  exact hfw (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hc (h.mono fun z hz => not_not.mp hz) hw)

private lemma mdiff_nonvanishing_punctured_nhood {D : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    {c : ℂ} (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, D (ofComplex z) ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hD0
  exact analytic_nonvanishing_nearby (fun z hz => mdiff_implies_analytic_on_upper_half_plane hD hz)
    τ.im_pos (by rwa [ofComplex_apply]) hc

private lemma modular_group_s_action_as_inverse (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := by
  rw [modular_S_smul]

private lemma modular_group_s_squared_eq_id (τ : ℍ) : ModularGroup.S • ModularGroup.S • τ = τ := by
  ext
  rw [modular_group_s_action_as_inverse, modular_group_s_action_as_inverse]
  simp

private lemma g_neg_x_eq_g_x_under_s_symmetry (hL : fourier_analytic_identities) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (h_last_hyp_2 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_log_height_6 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * G Y τ))
    {τ : ℍ} (hτ : D τ ≠ 0) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : G (-X) τ = G X τ := by
  have h1 := h_log_height_6 X (ModularGroup.S • τ) ((h_last_hyp_2 τ).1 hτ)
  rw [modular_group_s_squared_eq_id, modular_group_s_action_as_inverse] at h1
  simp only [h_log_height_6 _ τ hτ] at h1
  have key := (hL p).1 (fun Z => G (-Z) τ) (-X)
  simp only [neg_neg] at key
  rw [← key, h1]
  have g_nonzero_tau : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hadj : ∀ Y : Matrix (Fin 2) (Fin 2) (ZMod p), (-Y).adjugate = -Y.adjugate := fun Y => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  have hinner : ∀ Y, ∑ Z, ZMod.stdAddChar (matrix_trace_product_adjugate (-X) Y) * ZMod.stdAddChar (matrix_trace_product_adjugate Y Z) *
      G (-Z) τ = ∑ Z, ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * ZMod.stdAddChar (-matrix_trace_product_adjugate Y Z) * G Z τ := by
    intro Y
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun Z => by simp [matrix_trace_product_adjugate, hadj]
  simp only [hinner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => by field_simp

private lemma local_factorization_transfer_under_analytic_map {ι : Type*} [Fintype ι] {c : ℂ} {N : ℕ} {φ ψ A : ℂ → ℂ}
    {B : ι → ι → ℂ} {Gc g : ι → ℂ → ℂ}
    (hφ : ∀ᶠ z in 𝓝 c, φ z - c = (z - c) * ψ z) (hψ : ContinuousAt ψ c) (h_compact_support : ψ c ≠ 0)
    (hφc : ContinuousAt φ c) (hA : ContinuousAt A c) (hg : ∀ X, ContinuousAt (g X) c)
    (h_thousand_le : ∀ X, ∀ᶠ z in 𝓝[≠] c, g X z = (z - c) ^ N * Gc X z)
    (analyticity_hyp : ∀ X, ∀ᶠ z in 𝓝[≠] c, Gc X (φ z) = A z * ∑ Y, B X Y * Gc Y z) (X : ι) :
    g X c = ψ c ^ N * A c * ∑ Y, B X Y * g Y c := by
  have h_phi_fixes_c : φ c = c := by simpa [sub_eq_zero] using hφ.self_of_nhds
  have kernel_nonzero : ∀ᶠ z in 𝓝[≠] c, φ z ≠ c := by
    filter_upwards [nhdsWithin_le_nhds hφ, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hψ.eventually_ne h_compact_support)] with z h1 h2 h3 h
    rw [h, sub_self] at h1
    exact mul_ne_zero (sub_ne_zero.2 h2) h3 h1.symm
  have htend : Tendsto φ (𝓝[≠] c) (𝓝[≠] c) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa [h_phi_fixes_c] using hφc.tendsto : Tendsto φ (𝓝 c) (𝓝 c)).mono_left nhdsWithin_le_nhds)
      kernel_nonzero
  have hcomp : ∀ᶠ z in 𝓝[≠] c, (g X ∘ φ) z = ψ z ^ N * A z * ∑ Y, B X Y * g Y z := by
    filter_upwards [htend.eventually (h_thousand_le X), analyticity_hyp X, nhdsWithin_le_nhds hφ,
      Filter.eventually_all.2 h_thousand_le] with z h1 h2 h3 h5
    rw [Function.comp_apply, h1, h3, h2, mul_pow]
    simp only [h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by ring
  have := continuous_agreement_on_punctured_nhood ((hg X).comp_of_eq hφc h_phi_fixes_c) (by fun_prop) hcomp
  simpa [h_phi_fixes_c] using this

private lemma vanishing_sum_from_analytic_order_N {ι : Type*} [Fintype ι] {c : ℂ} {N k : ℕ} (hk : k < N)
    {Gc g F : ι → ℂ → ℂ} {H : ℂ → ℂ} {v : ι → ℂ} (hg : ∀ X, AnalyticAt ℂ (g X) c)
    (h_thousand_le : ∀ X, ∀ᶠ z in 𝓝[≠] c, g X z = (z - c) ^ N * Gc X z) (hF : ∀ X, AnalyticAt ℂ (F X) c)
    (hF0 : ∀ X, ∀ l < k, iteratedDeriv l (F X) c = 0) (h_diophantine_result : ∀ X, iteratedDeriv k (F X) c = v X)
    (hH : AnalyticAt ℂ H c) (h_lift_preserves_pair : ∀ᶠ z in 𝓝[≠] c, ∑ X, F X z * Gc X z = H z) :
    ∑ X, v X * g X c = 0 := by
  choose f hf hfc hFf using fun X => vanishing_derivatives_factorization (hF X) k (hF0 X)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h1 : ∀ᶠ z in 𝓝[≠] c, ∑ X, f X z * g X z = (z - c) ^ (m + 1) * H z := by
    filter_upwards [h_lift_preserves_pair, self_mem_nhdsWithin, Filter.eventually_all.2 h_thousand_le] with z h1 h2 h3
    apply mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.2 h2))
    rw [← h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [h3 X, hFf X z]
    ring
  have hc := continuous_agreement_on_punctured_nhood (by fun_prop) (by fun_prop) h1
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m), zero_mul, hfc, h_diophantine_result] at hc
  have transition_matrix_existence : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have : ∑ X, v X * g X c = k.factorial * ∑ X, v X / k.factorial * g X c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by field_simp
  rw [this, hc, mul_zero]

private lemma theta_function_analytic_at_upper_half_plane (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => modular_j_invariant_ratio (ofComplex z)) c := by
  have h := hO (ofComplex c)
  rw [show ((ofComplex c : ℍ) : ℂ) = c by rw [ofComplex_apply_of_im_pos hc]] at h
  have ha : AnalyticAt ℂ (fun z => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio (ofComplex c)) c := by
    by_contra hna
    rw [analyticOrderAt_of_not_analyticAt hna] at h
    split_ifs at h <;> norm_num at h
  exact (ha.add (analyticAt_const (v := modular_j_invariant_ratio (ofComplex c)))).congr (.of_forall fun z => by simp)

private lemma polynomial_composed_with_ofComplex_analytic (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (P : Polynomial ℂ) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => normalized_derivative_valuation_height_bounds_5 P (ofComplex z)) c := by
  have hf : AnalyticAt ℂ (fun z : ℂ => P.eval (modular_j_invariant_ratio (ofComplex z))) c := by
    simpa using (theta_function_analytic_at_upper_half_plane hO hc).aeval_polynomial P
  refine ((analyticAt_const (v := (2 * π * Complex.I)⁻¹)).mul hf.deriv).congr ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hc] with z hz
  simp only [normalized_derivative_valuation_height_bounds_5]
  rw [ofComplex_apply_of_im_pos hz]
  rfl

private lemma rational_weak_modular_form.mdiff_from {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hF : rational_weak_modular_form F) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : MDiff (F X) :=
  (hF.1.1.choose_spec.choose_spec X).1.1

private def has_analytic_vanishing_order_n (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (n : ℕ) (c : ℂ) : Prop :=
  ∀ X, ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ ∀ᶠ z in 𝓝[≠] c, h z = (z - c) ^ n * G X (ofComplex z)

private lemma analytic_det_of_analytic_matrix_entries_valuation_height_bounds_5 {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ}
    {c : ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => M z i j) c) :
    AnalyticAt ℂ (fun z => (M z).det) c := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  fun_prop

private lemma existence_of_vanishing_order_for_G (hL : fourier_analytic_identities) (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5)
    (hG : galois_compatibility_of_beta_valuation_height_bounds_5) (hS : distinct_vectors_ratio_approximation) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (h_last_hyp_2 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_log_height_6 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * G Y τ))
    (h_lift_preserves_pair : ∀ F, rational_weak_modular_form F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = normalized_derivative_valuation_height_bounds_5 P τ) {τ₂ : ℍ} (h0 : modular_j_invariant_ratio τ₂ ≠ 0) (h1 : modular_j_invariant_ratio τ₂ ≠ 1728)
    {c : ℂ} (hc : 0 < c.im) : ∃ n, has_analytic_vanishing_order_n G n c ∧ (c = τ₂ → n = 0) := by
  classical
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
    fun X₀ X => (if X = X₀ then 1 else 0) + (if X = -X₀ then 1 else 0)
  have boolean_component_weight : ∀ X₀ X, v X₀ (-X) = v X₀ X := by
    intro X₀ X
    simp only [v, neg_eq_iff_eq_neg, neg_neg]
    rw [add_comm]
  choose n F a hF h_f using fun X₀ =>
    even_function_modular_decomposition hW hE hG hS left_kernel_of_one_minus_eps h0 h1 (v X₀) (boolean_component_weight X₀)
  choose P hP using fun X₀ i => h_lift_preserves_pair (F X₀ i) (hF X₀ i)
  let M : ℂ → Matrix (Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix (Fin 2) (Fin 2) (ZMod p)) ℂ :=
    fun z X₀ X => ∑ i, a X₀ i * F X₀ i X (ofComplex z) +
      ((if X = X₀ then 1 else 0) - (if X = -X₀ then 1 else 0))
  let Hc : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ → ℂ :=
    fun X₀ z => ∑ i, a X₀ i * normalized_derivative_valuation_height_bounds_5 (P X₀ i) (ofComplex z)
  have analytic_at_m : ∀ w : ℂ, 0 < w.im → ∀ X₀ X, AnalyticAt ℂ (fun z => M z X₀ X) w := fun w hw X₀ X =>
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
      (mdiff_implies_analytic_on_upper_half_plane ((hF X₀ i).mdiff_from X) hw)).add analyticAt_const
  have h_analytic_on_nhd : ∀ X₀, AnalyticAt ℂ (Hc X₀) c := fun X₀ =>
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (polynomial_composed_with_ofComplex_analytic hO _ hc)
  have h_aeval_eq_zero : ∀ z : ℂ, D (ofComplex z) ≠ 0 → ∀ X,
      (M z).det * G X (ofComplex z) = ((M z).updateCol X fun X₀ => Hc X₀ z).det := by
    intro z hDz X
    have hmul : (M z) *ᵥ (fun X => G X (ofComplex z)) = fun X₀ => Hc X₀ z := by
      ext X₀
      simp only [Matrix.mulVec, dotProduct, M, Hc, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, g_neg_x_eq_g_x_under_s_symmetry hL h_last_hyp_2 h_log_height_6 hDz, sub_self, add_zero, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hP X₀ i _ hDz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y _ => by ring
    have h2 := congrArg (fun w => (M z).adjugate *ᵥ w) hmul
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h2
    have h3 := congrFun h2 X
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply] at h3
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using h3
  have term_dloyyo : (M τ₂).det ≠ 0 := by
    have : M τ₂ = (2 : ℂ) • 1 := by
      ext X₀ X
      simp only [M, ofComplex_apply, h_f, v, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rcases eq_or_ne X X₀ with rfl | h
      · simp only [ite_true]
        ring
      · simp only [h, Ne.symm h, ite_false]
        ring
    rw [this, Matrix.det_smul, Matrix.det_one]
    simp
  have hδ : AnalyticOnNhd ℂ (fun z => (M z).det) {z | 0 < z.im} := fun w hw =>
    analytic_det_of_analytic_matrix_entries_valuation_height_bounds_5 (analytic_at_m w hw)
  have kernel_nonzero := analytic_nonvanishing_nearby hδ τ₂.im_pos term_dloyyo hc
  obtain ⟨k, w, hw, hwc, pair_component_2⟩ := (hδ c hc).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    fun h => (h.filter_mono nhdsWithin_le_nhds).and kernel_nonzero |>.exists.elim fun z hz => hz.2 hz.1
  refine ⟨k, fun X => ⟨fun z => ((M z).updateCol X fun X₀ => Hc X₀ z).det / w z, ?_, ?_⟩, ?_⟩
  · refine (analytic_det_of_analytic_matrix_entries_valuation_height_bounds_5 fun i j => ?_).div hw hwc
    simp only [Matrix.updateCol_apply]
    split_ifs
    · exact h_analytic_on_nhd i
    · exact analytic_at_m c hc i j
  · filter_upwards [nhdsWithin_le_nhds pair_component_2, mdiff_nonvanishing_punctured_nhood hD hD0 hc,
      nhdsWithin_le_nhds (hw.continuousAt.eventually_ne hwc)] with z h1 h3 h4
    rw [← h_aeval_eq_zero z h3 X, h1, smul_eq_mul]
    field_simp
  · rintro rfl
    by_contra hk
    have := pair_component_2.self_of_nhds
    simp only [sub_self, zero_pow hk, zero_smul] at this
    exact term_dloyyo this

private lemma lower_vanishing_order_from_eigenvalue_condition (hL : fourier_analytic_identities) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (h_last_hyp_2 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_log_height_6 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * G Y τ))
    (h_lift_preserves_pair : ∀ F, rational_weak_modular_form F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = normalized_derivative_valuation_height_bounds_5 P τ) {c : ℂ} (hc : 0 < c.im) {N k : ℕ} (hk : k < N + 1)
    {φ ψ A : ℂ → ℂ} {B : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    {lam : ℂ} (hφ : ∀ᶠ z in 𝓝 c, φ z - c = (z - c) * ψ z) (hψ : ContinuousAt ψ c)
    (h_compact_support : ψ c ≠ 0) (hφc : ContinuousAt φ c) (hA : ContinuousAt A c)
    (is_homogeneous_2 : lam * conj (ψ c ^ (N + 1) * A c) = 1)
    (analyticity_hyp : ∀ X, ∀ᶠ z in 𝓝[≠] c,
      G X (ofComplex (φ z)) = A z * ∑ Y, B X Y * G Y (ofComplex z))
    (h_sum_eq_8 : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ, (∀ X, v (-X) = v X) →
      (∀ X, ∑ Y, conj (B X Y) * v Y = lam * v X) →
      ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ),
        (∀ i, rational_weak_modular_form (F i)) ∧
        ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z)) c = 0) ∧
          iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z)) c = v X)
    (hN : has_analytic_vanishing_order_n G (N + 1) c) : has_analytic_vanishing_order_n G N c := by
  choose g hg h_thousand_le using hN
  have h_d_nonempty := mdiff_nonvanishing_punctured_nhood hD hD0 hc
  have hlead := local_factorization_transfer_under_analytic_map (Gc := fun X z => G X (ofComplex z)) hφ hψ h_compact_support hφc hA
    (fun X => (hg X).continuousAt) h_thousand_le analyticity_hyp
  have heven : ∀ X, g (-X) c = g X c := fun X =>
    continuous_agreement_on_punctured_nhood (hg _).continuousAt (hg X).continuousAt (by
      filter_upwards [h_thousand_le (-X), h_thousand_le X, h_d_nonempty] with z h1 h2 h3
      rw [h1, h2, g_neg_x_eq_g_x_under_s_symmetry hL h_last_hyp_2 h_log_height_6 h3])
  have hconj : ∀ X, ∑ Y, conj (B X Y) * conj (g Y c) = lam * conj (g X c) := by
    intro X
    have h := congrArg conj (hlead X)
    simp only [map_mul, map_pow, map_sum] at h is_homogeneous_2
    rw [h]
    linear_combination -(∑ Y, conj (B X Y) * conj (g Y c)) * is_homogeneous_2
  obtain ⟨n, F, a, hF, conj_result⟩ := h_sum_eq_8 (fun X => conj (g X c)) (fun X => by simp [heven]) hconj
  choose P hP using fun i => h_lift_preserves_pair (F i) (hF i)
  have h_trace_zero := vanishing_sum_from_analytic_order_N hk (Gc := fun X z => G X (ofComplex z)) hg h_thousand_le
    (F := fun X z => ∑ i, a i * F i X (ofComplex z))
    (fun X => Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (mdiff_implies_analytic_on_upper_half_plane ((hF i).mdiff_from X) hc))
    (fun X => (conj_result X).1) (fun X => (conj_result X).2)
    (H := fun z => ∑ i, a i * normalized_derivative_valuation_height_bounds_5 (P i) (ofComplex z))
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (polynomial_composed_with_ofComplex_analytic hO _ hc))
    (by
      filter_upwards [h_d_nonempty] with z hz
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hP i _ hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ => by ring)
  have hγ : ∀ X, g X c = 0 := by
    have h1 : ((∑ X, ‖g X c‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h_trace_zero]
      push_cast
      exact Finset.sum_congr rfl fun X _ => by rw [Complex.conj_mul']
    rw [Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun X _ => sq_nonneg _] at h1
    simpa using h1
  intro X
  obtain ⟨Q, hQ⟩ := hg X
  refine ⟨dslope (g X) c, ⟨_, hQ.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [h_thousand_le X, self_mem_nhdsWithin] with z h1 h2
  rw [dslope_of_ne _ h2, slope_def_field, hγ, h1, div_eq_iff (sub_ne_zero.2 h2)]
  ring

private lemma ofComplex_neg_inverse_equals_S_action {z : ℂ} (hz : 0 < z.im) :
    ofComplex (-z)⁻¹ = ModularGroup.S • ofComplex z := by
  rw [← ofComplex_apply (ModularGroup.S • ofComplex z), modular_group_s_action_as_inverse, ofComplex_apply_of_im_pos hz]

private lemma modular_group_T_action_as_shift (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
  rw [modular_T_smul, coe_vadd, Complex.ofReal_one, add_comm]

private lemma ofComplex_add_one_equals_T_action {z : ℂ} (hz : 0 < z.im) :
    ofComplex (z + 1) = ModularGroup.T • ofComplex z := by
  rw [← ofComplex_apply (ModularGroup.T • ofComplex z), modular_group_T_action_as_shift, ofComplex_apply_of_im_pos hz]

private lemma vanishing_order_zero_transfer_via_analytic_map {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {c : ℂ} {φ A : ℂ → ℂ}
    {B : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hφ : AnalyticAt ℂ φ c) (hinj : Injective φ) (hA : AnalyticAt ℂ A c)
    (analyticity_hyp : ∀ X, ∀ᶠ z in 𝓝[≠] c,
      G X (ofComplex z) = A z * ∑ Y, B X Y * G Y (ofComplex (φ z)))
    (h : has_analytic_vanishing_order_n G 0 (φ c)) : has_analytic_vanishing_order_n G 0 c := by
  choose g hg h_thousand_le using h
  have htend : Tendsto φ (𝓝[≠] c) (𝓝[≠] (φ c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun z hz h => hz (hinj h))
  refine fun X => ⟨fun z => A z * ∑ Y, B X Y * g Y (φ z),
    hA.mul (Finset.analyticAt_fun_sum _ fun Y _ => analyticAt_const.mul ((hg Y).comp hφ)), ?_⟩
  filter_upwards [analyticity_hyp X, htend.eventually (Filter.eventually_all.2 h_thousand_le)] with z h1 h2
  simp [h1, h2]

private lemma modular_invariance_of_vanishing {D : ℍ → ℂ} {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (h_last_hyp_2 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_d_in_adjoin : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0)
    (h_log_height_6 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * G Y τ))
    (subordinate_pair_2 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ)
    (g : SL(2, ℤ)) : ∀ τ : ℍ, has_analytic_vanishing_order_n G 0 (g • τ : ℍ) ↔ has_analytic_vanishing_order_n G 0 τ := by
  classical
  have hS : ∀ τ : ℍ, has_analytic_vanishing_order_n G 0 (ModularGroup.S • τ : ℍ) → has_analytic_vanishing_order_n G 0 τ := fun τ h => by
    rw [modular_group_s_action_as_inverse] at h
    have hφ : AnalyticAt ℂ (fun z : ℂ => (-z)⁻¹) τ :=
      analyticAt_id.neg.inv (neg_ne_zero.2 τ.ne_zero)
    refine vanishing_order_zero_transfer_via_analytic_map (φ := fun z => (-z)⁻¹) (A := fun z => (-z)⁻¹ ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-matrix_trace_product_adjugate X Y)) hφ
      (inv_injective.comp neg_injective) (hφ.pow 2) (fun X => ?_) h
    filter_upwards [punctured_nhood_preserves_positive_im τ.im_pos, mdiff_nonvanishing_punctured_nhood hD hD0 τ.im_pos]
      with z hz hDz
    have h1 := h_log_height_6 X _ ((h_last_hyp_2 _).1 hDz)
    rw [modular_group_s_squared_eq_id, modular_group_s_action_as_inverse, ← ofComplex_neg_inverse_equals_S_action hz] at h1
    rw [h1, ofComplex_apply_of_im_pos hz, Finset.mul_sum]
    simp only [mul_assoc]
  have hT : ∀ τ : ℍ, has_analytic_vanishing_order_n G 0 (ModularGroup.T • τ : ℍ) ↔ has_analytic_vanishing_order_n G 0 τ := fun τ => by
    rw [modular_group_T_action_as_shift]
    refine ⟨fun h => vanishing_order_zero_transfer_via_analytic_map (φ := fun z => z + 1) (A := fun _ => 1)
      (B := fun X Y => if Y = X then (ZMod.stdAddChar X.det)⁻¹ else 0) (by fun_prop)
      (add_left_injective 1) analyticAt_const (fun X => ?_) h, fun h =>
      vanishing_order_zero_transfer_via_analytic_map (φ := fun z => z - 1) (A := fun _ => 1)
      (B := fun X Y => if Y = X then ZMod.stdAddChar X.det else 0) (by fun_prop)
      sub_left_injective analyticAt_const (fun X => ?_) (by simpa using h)⟩
    · filter_upwards [punctured_nhood_preserves_positive_im τ.im_pos, mdiff_nonvanishing_punctured_nhood hD hD0 τ.im_pos]
        with z hz hDz
      have kernel_nonzero : ZMod.stdAddChar X.det ≠ 0 := (AddChar.val_isUnit _ _).ne_zero
      simp [-ModularGroup.sl_moeb, ofComplex_add_one_equals_T_action hz, subordinate_pair_2 X _ hDz, kernel_nonzero]
    · have hc : 0 < ((τ : ℂ) + 1).im := by simpa using τ.im_pos
      filter_upwards [punctured_nhood_preserves_positive_im hc,           mdiff_nonvanishing_punctured_nhood hD hD0 hc] with z hz hDz
      have h1 := ofComplex_add_one_equals_T_action (z := z -          1) (by simpa using hz)
      rw [sub_add_cancel] at h1
      rw [h1] at hDz
      simp [-ModularGroup.sl_moeb, h1, subordinate_pair_2 X _ ((h_d_in_adjoin _).2 hDz)]
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact fun τ => ⟨hS τ, fun h => hS _ (by rwa [modular_group_s_squared_eq_id])⟩
    · exact hT
  | one => simp
  | mul x y _ _ hx hy => exact fun τ => by rw [mul_smul, hx, hy]
  | inv x _ hx => exact fun τ => by rw [← hx, smul_inv_smul]

private lemma derivative_power_at_special_points (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (τ : ℍ) {φ ψ : ℂ → ℂ}
    (hφ : ∀ᶠ z in 𝓝 (τ : ℂ), φ z - τ = (z - τ) * ψ z) (hψ : ContinuousAt ψ τ) (h_compact_support : ψ τ ≠ 0)
    (hφc : ContinuousAt φ τ)
    (hj : ∀ z : ℂ, 0 < z.im → modular_j_invariant_ratio (ofComplex (φ z)) = modular_j_invariant_ratio (ofComplex z)) :
    ψ τ ^ (if modular_j_invariant_ratio τ = 0 then 3 else if modular_j_invariant_ratio τ = 1728 then 2 else 1) = 1 := by
  have h := hO τ
  set n : ℕ := if modular_j_invariant_ratio τ = 0 then 3 else if modular_j_invariant_ratio τ = 1728 then 2 else 1 with hn
  have add_order_eq_n : analyticOrderAt (fun z : ℂ => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ) τ = n := by
    rw [h, hn]
    split_ifs <;> rfl
  obtain ⟨g, hg, alg_elem_in_bot_over_alg_closed, hfg⟩ :=
    ((theta_function_analytic_at_upper_half_plane hO τ.im_pos).sub analyticAt_const).analyticOrderAt_eq_natCast.1 add_order_eq_n
  have key := local_factorization_transfer_under_analytic_map (ι := Unit) (N := n) (A := fun _ => 1) (B := fun _ _ => 1)
    (Gc := fun _ z => (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ)⁻¹) (g := fun _ z => (g z)⁻¹) hφ hψ h_compact_support hφc
    continuousAt_const (fun _ => hg.continuousAt.inv₀ alg_elem_in_bot_over_alg_closed) (fun _ => by
      filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with z h1 h2
      have h3 : (z - τ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h2)
      simp only [Pi.sub_apply, smul_eq_mul] at h1
      rw [h1, mul_inv, mul_inv_cancel_left₀ h3])
    (fun _ => (punctured_nhood_preserves_positive_im τ.im_pos).mono fun z hz => by simp [hj z hz]) ()
  simpa [alg_elem_in_bot_over_alg_closed] using key.symm

open scoped Manifold in
theorem extend_modular_forms_smoothly (hL : fourier_analytic_identities) (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5) (hS : distinct_vectors_ratio_approximation) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (hR : theta_cubic_identities) (h_gen_membership : j_invariant_surjective_equiv) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (hp : 1000 ≤ p) {D : ℍ → ℂ} {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D)
    (hD0 : ∃ τ, D τ ≠ 0) (h_cast_nonneg : ∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ)
    (h_last_hyp_2 : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (h_d_in_adjoin : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0)
    (h_log_height_6 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * G Y τ))
    (subordinate_pair_2 : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ)
    (h_lift_preserves_pair : ∀ F, rational_weak_modular_form F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = normalized_derivative_valuation_height_bounds_5 P τ) :
    ∃ G' : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, (∀ X, MDiff (G' X)) ∧ ∀ X τ, D τ ≠ 0 → G' X τ = G X τ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Complex.exp (2 * π * Complex.I / 3) := ⟨_, rfl⟩
  have hprim : IsPrimitiveRoot ρ 3 := by
    simpa [hρ] using Complex.isPrimitiveRoot_exp 3 three_ne_zero
  have rho_existence : ρ ^ 3 = 1 := hprim.pow_eq_one
  have h_pow_bound_3 : ρ ^ 2 + ρ + 1 = 0 := by
    rw [← hprim.geom_sum_eq_zero (by norm_num)]
    simp [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
  have h_rho_im_pos : 0 < ρ.im := by
    rw [hρ, show 2 * π * Complex.I / 3 = (2 * π / 3 : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have rho_cont_diff : ρ + 1 ≠ 0 := fun h => by simp [eq_neg_of_add_eq_zero_left h] at h_rho_im_pos
  have rho_psi_eq_aeval : -ρ / (ρ + 1) = ρ ^ 2 := by
    rw [div_eq_iff rho_cont_diff]
    linear_combination -rho_existence - h_pow_bound_3
  have h_conj_sq : conj ρ = ρ ^ 2 := by
    rw [← Complex.inv_eq_conj (hprim.norm'_eq_one three_ne_zero)]
    exact inv_eq_of_mul_eq_one_right (by linear_combination rho_existence)
  have hI : 0 < Complex.I.im := by simp
  have h_phi_prop : ∀ᶠ z in 𝓝 Complex.I, (-z)⁻¹ - Complex.I = (z - Complex.I) * (-Complex.I / z) := by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with z hz
    field_simp
    linear_combination -Complex.I_sq
  have h_sum_eq_13 : ContinuousAt (fun z => -Complex.I / z) Complex.I :=
    continuousAt_const.div continuousAt_id Complex.I_ne_zero
  have h_is_integral_11 : ContinuousAt (fun z : ℂ => (-z)⁻¹) Complex.I :=
    continuousAt_id.neg.inv₀ (neg_ne_zero.2 Complex.I_ne_zero)
  have neg_i_div_i : -Complex.I / Complex.I = -1 := by rw [neg_div, div_self Complex.I_ne_zero]
  have h_rho_prop : ∀ᶠ z in 𝓝 ρ, (-(z + 1))⁻¹ - ρ = (z - ρ) * (-ρ / (z + 1)) := by
    filter_upwards [(by fun_prop : ContinuousAt (· + 1) ρ).eventually_ne rho_cont_diff] with z hz
    field_simp
    linear_combination -h_pow_bound_3
  have comp_ring_hom_eq : ContinuousAt (fun z => -ρ / (z + 1)) ρ := continuousAt_const.div (by fun_prop) rho_cont_diff
  have h_rho_lower_bound : ContinuousAt (fun z : ℂ => (-(z + 1))⁻¹) ρ :=
    ContinuousAt.inv₀ (by fun_prop) (neg_ne_zero.2 rho_cont_diff)
  have h_delta_bound_3 : ρ ^ 2 ≠ 0 := pow_ne_zero _ (hprim.ne_zero three_ne_zero)
  have hST : ∀ z : ℂ, 0 < z.im →
      ofComplex (-(z + 1))⁻¹ = ModularGroup.S • ModularGroup.T • ofComplex z := fun z hz => by
    rw [ofComplex_neg_inverse_equals_S_action (by simpa using hz), ofComplex_add_one_equals_T_action hz]
  have h_partition_prop : ∀ (g : SL(2, ℤ)) τ, modular_j_invariant_ratio (g • τ) = modular_j_invariant_ratio τ := fun g τ =>
    ((h_gen_membership.2 τ _).2 ⟨g, rfl⟩).symm
  have radical_mem : modular_j_invariant_ratio ⟨_, hI⟩ = 1728 := by
    have := derivative_power_at_special_points hO ⟨_, hI⟩ h_phi_prop h_sum_eq_13 (by simp [neg_i_div_i]) h_is_integral_11 fun z hz => by
      rw [ofComplex_neg_inverse_equals_S_action hz, h_partition_prop]
    simp only [neg_i_div_i] at this
    by_contra h1
    rw [ite_eq_right h1] at this
    split_ifs at this <;> norm_num at this
  have h_j_ratio_zero : modular_j_invariant_ratio ⟨_, h_rho_im_pos⟩ = 0 := by
    have := derivative_power_at_special_points hO ⟨_, h_rho_im_pos⟩ h_rho_prop comp_ring_hom_eq (rho_psi_eq_aeval ▸ h_delta_bound_3) h_rho_lower_bound fun z hz => by
      rw [hST z hz, h_partition_prop, h_partition_prop]
    simp only [rho_psi_eq_aeval] at this
    by_contra h1
    rw [ite_eq_right h1, ← pow_mul, hprim.pow_eq_one_iff_dvd] at this
    split_ifs at this <;> norm_num at this
  obtain ⟨τ₂, hτ₂⟩ := h_gen_membership.1 1
  have hdesc : ∀ c : ℂ, 0 < c.im → (∀ N, has_analytic_vanishing_order_n G (N + 1) c → has_analytic_vanishing_order_n G N c) → has_analytic_vanishing_order_n G 0 c := by
    intro c hc h
    obtain ⟨n, hn, -⟩ := existence_of_vanishing_order_for_G hL hW hE hG hS left_kernel_of_one_minus_eps hO hD hD0 h_last_hyp_2 h_log_height_6 h_lift_preserves_pair (τ₂ := τ₂)
      (by simp [hτ₂]) (by norm_num [hτ₂]) hc
    exact Nat.decreasingInduction (fun N _ => h N) hn n.zero_le
  have h_vanishing_order : has_analytic_vanishing_order_n G 0 Complex.I := by
    refine hdesc _ hI fun N => lower_vanishing_order_from_eigenvalue_condition hL hO hD hD0 h_last_hyp_2 h_log_height_6 h_lift_preserves_pair hI (k := N % 2)
      (Nat.lt_succ_of_le (Nat.mod_le N 2)) (A := fun z => z ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-matrix_trace_product_adjugate X Y)) (lam := (-1) ^ (N % 2))
      h_phi_prop h_sum_eq_13 (by simp [neg_i_div_i]) h_is_integral_11 (by fun_prop) ?_ (fun X => ?_) fun v boolean_component_weight hU =>
        iterated_derivative_approximation_existence hW hE hG hS left_kernel_of_one_minus_eps hR hO hp _ (Nat.mod_lt N two_pos) v boolean_component_weight
          fun X => ?_
    · rw [neg_i_div_i, Complex.I_sq, ← neg_one_pow_eq_pow_mod_two, pow_succ]
      simp [← mul_pow]
    · filter_upwards [punctured_nhood_preserves_positive_im hI, mdiff_nonvanishing_punctured_nhood hD hD0 hI] with z hz hDz
      rw [ofComplex_neg_inverse_equals_S_action hz, h_log_height_6 X _ hDz, Finset.mul_sum, ofComplex_apply_of_im_pos hz]
      simp only [mul_assoc]
    · rw [← hU X, fourier_transform_on_matrices, Finset.mul_sum]
      simp [AddChar.map_neg_eq_conj, mul_assoc]
  have analytic_vanishing : has_analytic_vanishing_order_n G 0 ρ := by
    refine hdesc _ h_rho_im_pos fun N => lower_vanishing_order_from_eigenvalue_condition hL hO hD hD0 h_last_hyp_2 h_log_height_6 h_lift_preserves_pair h_rho_im_pos (k := N % 3)
      (Nat.lt_succ_of_le (Nat.mod_le N 3)) (A := fun z => (z + 1) ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * ZMod.stdAddChar Y.det)
      (lam := ρ ^ (2 * (N % 3))) h_rho_prop comp_ring_hom_eq (rho_psi_eq_aeval ▸ h_delta_bound_3) h_rho_lower_bound (by fun_prop) ?_ (fun X => ?_)
      fun v boolean_component_weight hU => hρ ▸ vanishing_derivatives_approximation hW hE hG hS left_kernel_of_one_minus_eps hR hO hp _
        (Nat.mod_lt N three_pos) v boolean_component_weight fun X => ?_
    · have h1 : ρ + 1 = -ρ ^ 2 := by linear_combination h_pow_bound_3
      rw [rho_psi_eq_aeval, h1, neg_sq, map_mul, map_pow, map_pow, map_pow, map_pow, h_conj_sq]
      simp only [← pow_mul, ← pow_add]
      rw [hprim.pow_eq_one_iff_dvd]
      omega
    · filter_upwards [punctured_nhood_preserves_positive_im h_rho_im_pos, mdiff_nonvanishing_punctured_nhood hD hD0 h_rho_im_pos]
        with z hz hDz
      rw [hST z hz, h_log_height_6 X _ ((h_d_in_adjoin _).1 hDz), Finset.mul_sum, modular_group_T_action_as_shift]
      simp only [subordinate_pair_2 _ _ hDz, mul_assoc]
      rw [ofComplex_apply_of_im_pos hz]
    · rw [← hρ, ← hU X, fourier_transform_on_matrices, Finset.mul_sum]
      simp [AddChar.map_neg_eq_conj, mul_assoc]
  have cubic_diophantine_bound_for_helper_fn : ∀ τ : ℍ, has_analytic_vanishing_order_n G 0 τ := fun τ => by
    by_cases h0 : modular_j_invariant_ratio τ = 0
    · obtain ⟨g, rfl⟩ := (h_gen_membership.2 _ τ).1 (h_j_ratio_zero.trans h0.symm)
      exact (modular_invariance_of_vanishing hD hD0 h_last_hyp_2 h_d_in_adjoin h_log_height_6 subordinate_pair_2 g _).2 analytic_vanishing
    by_cases h1 : modular_j_invariant_ratio τ = 1728
    · obtain ⟨g, rfl⟩ := (h_gen_membership.2 _ τ).1 (radical_mem.trans h1.symm)
      exact (modular_invariance_of_vanishing hD hD0 h_last_hyp_2 h_d_in_adjoin h_log_height_6 subordinate_pair_2 g _).2 h_vanishing_order
    obtain ⟨n, hn, quadratic_form_real_part_nonnegativity⟩ := existence_of_vanishing_order_for_G hL hW hE hG hS left_kernel_of_one_minus_eps hO hD hD0 h_last_hyp_2 h_log_height_6 h_lift_preserves_pair h0 h1 τ.im_pos
    exact quadratic_form_real_part_nonnegativity rfl ▸ hn
  choose h hh h_maps_to_set using cubic_diophantine_bound_for_helper_fn
  simp only [pow_zero, one_mul] at h_maps_to_set
  have heq : ∀ X τ, D τ ≠ 0 → h τ X τ = G X τ := fun X τ hτ => by
    simpa using continuous_agreement_on_punctured_nhood (hh τ X).continuousAt
      (UpperHalfPlane.mdifferentiableAt_iff.1 (h_cast_nonneg X τ hτ)).continuousAt (h_maps_to_set τ X)
  refine ⟨fun X τ => h τ X τ, fun X τ => UpperHalfPlane.mdifferentiableAt_iff.2 ?_, heq⟩
  refine (hh τ X).differentiableAt.congr_of_eventuallyEq ?_
  rw [← nhdsNE_sup_pure]
  refine eventually_sup.2 ⟨?_, by simp⟩
  filter_upwards [h_maps_to_set τ X, mdiff_nonvanishing_punctured_nhood hD hD0 τ.im_pos] with z h1 h2
  rw [h1, Function.comp_apply, heq X _ h2]

end valuation_height_bounds_4
