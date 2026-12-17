import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace main_result_28

def punctured_ball (δ : ℝ) : Set ℂ := ball (0 : ℂ) δ \ {0}

lemma punctured_ball_measurable (δ : ℝ) : MeasurableSet (punctured_ball δ) :=
  measurableSet_ball.diff (measurableSet_singleton 0)

lemma punctured_ball_finite_measure (δ : ℝ) : volume (punctured_ball δ) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma punctured_ball_mem_iff {δ : ℝ} {s : ℂ} : s ∈ punctured_ball δ ↔ s ≠ 0 ∧ ‖s‖ < δ := by
  simp [punctured_ball, and_comm]

lemma lintegral_bounded_finite {δ M : ℝ} {v : ℂ → ℝ} (h : ∀ s ∈ punctured_ball δ, v s ≤ M) :
    ∫⁻ s in punctured_ball δ, ENNReal.ofReal (v s) < ⊤ := by
  calc ∫⁻ s in punctured_ball δ, ENNReal.ofReal (v s) ≤ ∫⁻ _ in punctured_ball δ, ENNReal.ofReal M :=
        setLIntegral_mono' (punctured_ball_measurable δ) fun s hs => ENNReal.ofReal_le_ofReal (h s hs)
    _ = ENNReal.ofReal M * volume (punctured_ball δ) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (punctured_ball_finite_measure δ)

lemma lintegral_dominated_finite {δ K : ℝ} {u v : ℂ → ℝ} (hK : 0 ≤ K) (h : ∀ s ∈ punctured_ball δ, u s ≤ K * v s)
    (fatou_component : ∫⁻ s in punctured_ball δ, ENNReal.ofReal (v s) < ⊤) : ∫⁻ s in punctured_ball δ, ENNReal.ofReal (u s) < ⊤ := by
  have : ∫⁻ s in punctured_ball δ, ENNReal.ofReal (u s) ≤
      ENNReal.ofReal K * ∫⁻ s in punctured_ball δ, ENNReal.ofReal (v s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (punctured_ball_measurable δ) fun s hs => ?_
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (h s hs)
  exact this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fatou_component)

lemma lintegral_norm_pow_finite_iff {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∫⁻ s in punctured_ball δ, ENNReal.ofReal (‖s‖ ^ y) < ⊤ ↔ -2 < y := by
  set f : ℝ → ℝ := (Ioo 0 δ).indicator fun t => t ^ y with hf_def
  have hmem : ∀ s : ℂ, ‖s‖ ∈ Ioo 0 δ ↔ s ∈ punctured_ball δ := by
    intro s; rw [punctured_ball_mem_iff, mem_Ioo, norm_pos_iff]
  have hf : ∀ s : ℂ, ENNReal.ofReal (f ‖s‖) =
      (punctured_ball δ).indicator (fun s : ℂ => ENNReal.ofReal (‖s‖ ^ y)) s := by
    intro s
    by_cases hs : s ∈ punctured_ball δ
    · rw [indicator_of_mem hs, hf_def, indicator_of_mem ((hmem s).2 hs)]
    · rw [indicator_of_notMem hs, hf_def, indicator_of_notMem (mt (hmem s).1 hs),
        ENNReal.ofReal_zero]
  have hfm : Measurable f := (measurable_id.pow_const y).indicator measurableSet_Ioo
  have rational_in_zmultiples_implies_zero : ∀ t, 0 ≤ f t := fun t => by
    rw [hf_def]; exact indicator_nonneg (fun t ht => Real.rpow_nonneg ht.1.le _) t
  have h1 : ∫⁻ s in punctured_ball δ, ENNReal.ofReal (‖s‖ ^ y) = ∫⁻ s : ℂ, ENNReal.ofReal (f ‖s‖) := by
    rw [← lintegral_indicator (punctured_ball_measurable δ)]
    exact lintegral_congr fun s => (hf s).symm
  rw [h1, lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable
    (f := fun s : ℂ => f ‖s‖) (hfm.comp measurable_norm).aestronglyMeasurable
    (Eventually.of_forall fun s => rational_in_zmultiples_implies_zero _),
    integrable_fun_norm_addHaar volume, Complex.finrank_real_complex]
  have h2 : (fun t : ℝ => t ^ (2 - 1) • f t) = (Ioo 0 δ).indicator fun t => t ^ (y + 1) := by
    funext t
    by_cases ht : t ∈ Ioo 0 δ
    · rw [indicator_of_mem ht, hf_def, indicator_of_mem ht, smul_eq_mul,
        Real.rpow_add_one ht.1.ne']
      norm_num; ring
    · rw [indicator_of_notMem ht, hf_def, indicator_of_notMem ht, smul_zero]
  rw [h2, integrableOn_iff_integrable_of_support_subset, integrable_indicator_iff measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  · constructor <;> intro h <;> linarith
  · intro t ht
    by_contra h'
    exact ht (indicator_of_notMem (fun h'' => h' h''.1) _)

lemma punctured_ball_subset_annulus {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ1 : δ ≤ 1) (hδr : δ ≤ r / 2) :
    punctured_ball δ ⊆ punctured_disk e (r / 2) := by
  intro s hs
  rw [punctured_ball_mem_iff] at hs
  refine ⟨hs.1, ?_⟩
  calc ‖s‖ ^ e ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (hs.2.le.trans hδ1) he.ne'
    _ < δ := hs.2
    _ ≤ r / 2 := hδr

lemma lintegral_annulus_punctured_ball_equiv {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδr : δ ≤ r / 2) {v : ℂ → ℝ} (fatou_component : ContinuousOn v (punctured_disk e r)) :
    ∫⁻ s in punctured_disk e (r / 2), ENNReal.ofReal (v s) < ⊤ ↔
      ∫⁻ s in punctured_ball δ, ENNReal.ofReal (v s) < ⊤ := by
  have hsub := punctured_ball_subset_annulus he hδ1 hδr
  set K : Set ℂ := {s | δ ≤ ‖s‖ ∧ ‖s‖ ^ e ≤ r / 2} with h_k_def_2
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le (continuous_norm.pow e) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max 1 (r / 2), fun s hs => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      by_cases h : ‖s‖ ≤ 1
      · exact h.trans (le_max_left _ _)
      · push Not at h
        exact (le_self_pow₀ h.le he.ne').trans (hs.2.trans (le_max_right _ _))
  have h_finrank_le : K ⊆ punctured_disk e r := fun s hs =>
    ⟨norm_pos_iff.1 (hδ.trans_le hs.1), hs.2.trans_lt (by linarith)⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (fatou_component.mono h_finrank_le)
  have hK : ∫⁻ s in K, ENNReal.ofReal (v s) < ⊤ := by
    calc ∫⁻ s in K, ENNReal.ofReal (v s) ≤ ∫⁻ _ in K, ENNReal.ofReal M :=
          setLIntegral_mono' hKc.measurableSet fun s hs => ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs))
      _ = ENNReal.ofReal M * volume K := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.measure_lt_top
  constructor
  · intro h; exact (lintegral_mono_set hsub).trans_lt h
  · intro h
    have hcov : punctured_disk e (r / 2) ⊆ punctured_ball δ ∪ K := by
      intro s hs
      by_cases h1 : ‖s‖ < δ
      · exact Or.inl (punctured_ball_mem_iff.2 ⟨hs.1, h1⟩)
      · exact Or.inr ⟨not_lt.1 h1, hs.2.le⟩
    calc ∫⁻ s in punctured_disk e (r / 2), ENNReal.ofReal (v s)
        ≤ ∫⁻ s in punctured_ball δ ∪ K, ENNReal.ofReal (v s) := lintegral_mono_set hcov
      _ ≤ _ := lintegral_union_le _ _ _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h, hK⟩

lemma deriv_monomial_norm (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (branch_map β e) s‖ = e * ‖s‖ ^ adjusted_growth_exponent β e := by
  cases β with
  | none =>
    have h : branch_map none e = fun s : ℂ => s ^ (-(e : ℤ)) := by
      funext s; simp [branch_map, zpow_neg, zpow_natCast]
    rw [h, deriv_zpow, norm_mul, norm_zpow]
    simp [adjusted_growth_exponent]
    left; ring_nf
  | some b =>
    have h : branch_map (some b) e = fun s : ℂ => b + s ^ ((e : ℤ)) := by
      funext s; simp [branch_map, zpow_natCast]
    rw [h, deriv_const_add, deriv_zpow, norm_mul, norm_zpow]
    simp [adjusted_growth_exponent]


def ultraproduct_valuation_hierarchy (δ : ℝ) (w : ℂ → ℝ) (y : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ s ∈ punctured_ball δ, c * ‖s‖ ^ y ≤ w s ∧ w s ≤ C * ‖s‖ ^ y

lemma ultraproduct_valuation_hierarchy.mono {δ δ' y : ℝ} {w : ℂ → ℝ} (h : ultraproduct_valuation_hierarchy δ w y) (hδ : δ' ≤ δ) : ultraproduct_valuation_hierarchy δ' w y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => h s (by rw [punctured_ball_mem_iff] at hs ⊢; exact ⟨hs.1, hs.2.trans_le hδ⟩)⟩

lemma ultraproduct_valuation_hierarchy.congr {δ y : ℝ} {w w' : ℂ → ℝ} (h : ultraproduct_valuation_hierarchy δ w y) (hw : ∀ s ∈ punctured_ball δ, w s = w' s) :
    ultraproduct_valuation_hierarchy δ w' y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => hw s hs ▸ h s hs⟩

lemma ultraproduct_valuation_hierarchy.approx_eq_gamma {δ y y' : ℝ} {w : ℂ → ℝ} (h : ultraproduct_valuation_hierarchy δ w y) (hy : y = y') : ultraproduct_valuation_hierarchy δ w y' := hy ▸ h

lemma ultraproduct_valuation_hierarchy.mul {δ y y' : ℝ} {w w' : ℂ → ℝ} (h : ultraproduct_valuation_hierarchy δ w y) (h' : ultraproduct_valuation_hierarchy δ w' y') :
    ultraproduct_valuation_hierarchy δ (fun s => w s * w' s) (y + y') := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  obtain ⟨c', C', hc', hC', h'⟩ := h'
  refine ⟨c * c', C * C', mul_pos hc hc', mul_nonneg hC hC', fun s hs => ?_⟩
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 (punctured_ball_mem_iff.1 hs).1
  have one_point_to_pair_snd := Real.rpow_pos_of_pos hs0 y
  have h_rpow_pos := Real.rpow_pos_of_pos hs0 y'
  have a1 := h s hs
  have a2 := h' s hs
  have kronecker_delta_index : 0 ≤ w s := (by positivity : (0 : ℝ) ≤ c * ‖s‖ ^ y).trans a1.1
  have period_matrix_prop : 0 ≤ w' s := (by positivity : (0 : ℝ) ≤ c' * ‖s‖ ^ y').trans a2.1
  rw [Real.rpow_add hs0]
  constructor
  · calc c * c' * (‖s‖ ^ y * ‖s‖ ^ y') = (c * ‖s‖ ^ y) * (c' * ‖s‖ ^ y') := by ring
      _ ≤ w s * w' s := mul_le_mul a1.1 a2.1 (by positivity) kronecker_delta_index
  · calc w s * w' s ≤ (C * ‖s‖ ^ y) * (C' * ‖s‖ ^ y') := mul_le_mul a1.2 a2.2 period_matrix_prop (by positivity)
      _ = C * C' * (‖s‖ ^ y * ‖s‖ ^ y') := by ring

lemma weight_cond_lintegral_finite_iff {δ y : ℝ} (hδ : 0 < δ) {w : ℂ → ℝ} (h : ultraproduct_valuation_hierarchy δ w y) :
    ∫⁻ s in punctured_ball δ, ENNReal.ofReal (w s) < ⊤ ↔ -2 < y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  rw [← lintegral_norm_pow_finite_iff hδ y]
  constructor
  · intro hw
    refine lintegral_dominated_finite (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    exact (h s hs).1
  · intro hp
    exact lintegral_dominated_finite hC (fun s hs => (h s hs).2) hp

lemma weight_cond_norm_sq_equiv {δ y : ℝ} {w : ℂ → ℝ} (F : ℂ → ℂ) (h : ultraproduct_valuation_hierarchy δ w y) :
    ∫⁻ s in punctured_ball δ, ENNReal.ofReal (‖F s‖ ^ 2 * w s) < ⊤ ↔
      ∫⁻ s in punctured_ball δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ y) < ⊤ := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  constructor
  · intro hw
    refine lintegral_dominated_finite (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    calc c * (‖F s‖ ^ 2 * ‖s‖ ^ y) = ‖F s‖ ^ 2 * (c * ‖s‖ ^ y) := by ring
      _ ≤ ‖F s‖ ^ 2 * w s := mul_le_mul_of_nonneg_left (h s hs).1 (by positivity)
  · intro hp
    refine lintegral_dominated_finite hC (fun s hs => ?_) hp
    calc ‖F s‖ ^ 2 * w s ≤ ‖F s‖ ^ 2 * (C * ‖s‖ ^ y) :=
          mul_le_mul_of_nonneg_left (h s hs).2 (by positivity)
      _ = C * (‖F s‖ ^ 2 * ‖s‖ ^ y) := by ring

lemma differentiable_lintegral_bounded_near_origin (l : entropy_admissibility) {δ : ℝ} (hδ : 0 < δ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (punctured_ball δ))
    (hL : ∫⁻ s in punctured_ball δ, ‖G s‖ₑ ^ 2 < ⊤) : ∃ M δ' : ℝ, 0 < δ' ∧ ∀ s ∈ punctured_ball δ', ‖G s‖ ≤ M := by
  have hball : ∀ ξ : complex_vector_main_multivariable_approximation 1, ξ ∈ ball (0 : complex_vector_main_multivariable_approximation 1) δ ↔ ‖ξ 0‖ < δ := by
    intro ξ
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ, Fin.forall_fin_one]
  have h_ball_nonzero_iff : ∀ ξ : complex_vector_main_multivariable_approximation 1, ξ ∈ {ξ ∈ ball (0 : complex_vector_main_multivariable_approximation 1) δ | ξ 0 ≠ 0} ↔ ξ 0 ∈ punctured_ball δ := by
    intro ξ
    rw [punctured_ball_mem_iff, mem_ofPred_eq, hball, and_comm]
  have h_vf_bound : Differentiable ℂ (fun ξ : complex_vector_main_multivariable_approximation 1 => ξ 0) := differentiable_apply 0
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ball (0 : complex_vector_main_multivariable_approximation 1) δ ⊆ closure {ξ ∈ ball (0 : complex_vector_main_multivariable_approximation 1) δ | ξ 0 ≠ 0} := by
    have hd : Dense ((fun ξ : complex_vector_main_multivariable_approximation 1 => ξ 0) ⁻¹' {0}ᶜ) :=
      (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval 0)
    exact hd.open_subset_closure_inter isOpen_ball
  have hdiff : DifferentiableOn ℂ (fun ξ : complex_vector_main_multivariable_approximation 1 => G (ξ 0))
      {ξ ∈ ball (0 : complex_vector_main_multivariable_approximation 1) δ | ξ 0 ≠ 0} :=
    hG.comp h_vf_bound.differentiableOn (fun ξ hξ => (h_ball_nonzero_iff ξ).1 hξ)
  have hint : ∀ ξ ∈ ball (0 : complex_vector_main_multivariable_approximation 1) δ, ∃ ρ > 0,
      ∫⁻ z in ball ξ ρ ∩ {ξ ∈ ball (0 : complex_vector_main_multivariable_approximation 1) δ | ξ 0 ≠ 0}, ‖G (z 0)‖ₑ ^ 2 < ⊤ := by
    intro ξ _
    refine ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) ?_⟩
    have hE := volume_preserving_funUnique (Fin 1) ℂ
    have key := hE.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (fun z => ‖G z‖ₑ ^ 2) (punctured_ball δ)
    have h_set_eq_singleton : {ξ ∈ ball (0 : complex_vector_main_multivariable_approximation 1) δ | ξ 0 ≠ 0} =
        (MeasurableEquiv.funUnique (Fin 1) ℂ) ⁻¹' punctured_ball δ := by
      ext ξ
      exact h_ball_nonzero_iff ξ
    rw [h_set_eq_singleton]
    exact key.trans_lt hL
  obtain ⟨g, hg, h_estimate_2⟩ := l.covering_analytic_ext 1 (ball 0 δ) (fun ξ => ξ 0) (fun ξ => G (ξ 0)) isOpen_ball
    h_vf_bound.differentiableOn nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hdiff hint
  have hc : ContinuousAt g 0 :=
    hg.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨ε, hε, inv_g_le_eps⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨‖g 0‖ + 1, min δ ε, lt_min hδ hε, fun s hs => ?_⟩
  rw [punctured_ball_mem_iff] at hs
  have hξ : (fun _ : Fin 1 => s) ∈ {ξ ∈ ball (0 : complex_vector_main_multivariable_approximation 1) δ | ξ 0 ≠ 0} := by
    rw [h_ball_nonzero_iff, punctured_ball_mem_iff]
    exact ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hgs : g (fun _ => s) = G s := h_estimate_2 hξ
  have hd : dist (fun _ : Fin 1 => s) 0 < ε := by
    rw [dist_zero_right, pi_norm_const]
    exact hs.2.trans_le (min_le_right _ _)
  have h1 := inv_g_le_eps hd
  rw [hgs, dist_eq_norm] at h1
  calc ‖G s‖ = ‖(G s - g 0) + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖G s - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ ‖g 0‖ + 1 := by linarith

lemma weighted_lintegral_implies_growth_class (l : entropy_admissibility) {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (N : ℤ)
    (hF : DifferentiableOn ℂ F (punctured_ball δ))
    (hL : ∫⁻ s in punctured_ball δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ)) < ⊤) :
    bounded_order_at_origin F N := by
  have hG : DifferentiableOn ℂ (fun s => F s * s ^ (-N)) (punctured_ball δ) :=
    hF.mul (differentiableOn_zpow (-N) _ (Or.inl fun h => (punctured_ball_mem_iff.1 h).1 rfl))
  have bound_result : ∫⁻ s in punctured_ball δ, ‖F s * s ^ (-N)‖ₑ ^ 2 < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) hL
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_zpow,
      Real.rpow_intCast, mul_pow, ← zpow_natCast (‖s‖ ^ (-N)), ← zpow_mul]
    congr 3
    push_cast
    ring
  obtain ⟨M, δ', h_delta_prime_bound, hM⟩ := differentiable_lintegral_bounded_near_origin l hδ hG bound_result
  refine ⟨M, eventually_nhdsWithin_iff.2
    (Metric.eventually_nhds_iff.2 ⟨δ', h_delta_prime_bound, fun s hs hs0 => ?_⟩)⟩
  have h_derivation_6 : s ≠ 0 := hs0
  have h_morphism_respects_3 : s ∈ punctured_ball δ' := punctured_ball_mem_iff.2 ⟨h_derivation_6, by rwa [dist_zero_right] at hs⟩
  have h1 := hM s h_morphism_respects_3
  have h2 : F s = (F s * s ^ (-N)) * s ^ N := by
    rw [mul_assoc, zpow_neg_mul_zpow_self N h_derivation_6, mul_one]
  rw [h2, norm_mul, norm_zpow]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma growth_class_implies_local_bound {F : ℂ → ℂ} {N : ℤ} (h : bounded_order_at_origin F N) :
    ∃ K δ' : ℝ, 0 < δ' ∧ ∀ s ∈ punctured_ball δ', ‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ) ≤ K := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ', h_delta_prime_bound, h_local_choice⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c ^ 2, δ', h_delta_prime_bound, fun s hs => ?_⟩
  rw [punctured_ball_mem_iff] at hs
  have h1 : ‖F s‖ ≤ c * ‖s‖ ^ N := h_local_choice (by rw [dist_zero_right]; exact hs.2) hs.1
  have hs0 : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs.1
  have h2 : ‖F s‖ ^ 2 ≤ (c * ‖s‖ ^ N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) = c ^ 2 := by
    rw [mul_pow, ← zpow_natCast (‖s‖ ^ N), ← zpow_mul, mul_assoc, ← zpow_add₀ hs0,
      show N * ((2 : ℕ) : ℤ) + -2 * N = 0 by push_cast; ring, zpow_zero, mul_one]
  rw [Real.rpow_intCast]
  calc ‖F s‖ ^ 2 * ‖s‖ ^ (-2 * N) ≤ (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = c ^ 2 := h3


lemma deriv_weight_function_norm_sq (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (branch_map β e) s‖ ^ 2 = (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (adjusted_growth_exponent β e : ℝ)) := by
  rw [deriv_monomial_norm, mul_pow, ← Real.rpow_intCast,
    ← Real.rpow_natCast (‖s‖ ^ ((adjusted_growth_exponent β e : ℤ) : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  push_cast
  ring

lemma deriv_weight_function_satisfies_weight_cond (β : Option ℂ) {e : ℕ} (he : 0 < e) (δ : ℝ) :
    ultraproduct_valuation_hierarchy δ (fun s => ‖deriv (branch_map β e) s‖ ^ 2) (2 * (adjusted_growth_exponent β e : ℝ)) :=
  ⟨(e : ℝ) ^ 2, (e : ℝ) ^ 2, pow_pos (Nat.cast_pos.2 he) 2, by positivity, fun s _ => by
    dsimp only; rw [deriv_weight_function_norm_sq]; exact ⟨le_rfl, le_rfl⟩⟩

lemma exp_composition_weight_cond {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : log_growth_condition_height_bound_conjectures_3 σ φ a) :
    ∃ δ > 0, ultraproduct_valuation_hierarchy δ (fun s => Real.exp (φ (σ s))) (2 * a) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ, hδ, h_local_choice⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨δ, hδ, Real.exp (-c), Real.exp c, Real.exp_pos _, (Real.exp_pos _).le, fun s hs => ?_⟩
  rw [punctured_ball_mem_iff] at hs
  have h1 := h_local_choice (by rw [dist_zero_right]; exact hs.2) hs.1
  have hx : Real.exp (a * Real.log (‖s‖ ^ 2)) = ‖s‖ ^ (2 * a) := by
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 hs.1), Real.log_pow]
    congr 1
    push_cast
    ring
  rw [← hx, ← Real.exp_add, ← Real.exp_add]
  rw [abs_le] at h1
  constructor <;> apply Real.exp_le_exp.2 <;> linarith [h1.1, h1.2]

lemma negate_x {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : log_growth_condition_height_bound_conjectures_3 σ φ a) :
    log_growth_condition_height_bound_conjectures_3 σ (fun x => -φ x) (-a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun s hs => ?_⟩
  rw [← abs_neg]
  convert hs using 2
  ring

lemma inverse_power_weight_cond (β : Option ℂ) (e : ℕ) (m : ℕ) :
    ultraproduct_valuation_hierarchy 1 (fun s => ((1 + ‖branch_map β e s‖ ^ 2) ^ m)⁻¹)
      (2 * (((β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ)) : ℝ)) := by
  cases β with
  | none =>
    refine ⟨(2 ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [punctured_ball_mem_iff] at hs
    have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs.1
    set Y := ‖branch_map none e s‖ ^ 2 with hY
    have tau_im_bound : Y = ((‖s‖ ^ e)⁻¹) ^ 2 := by
      rw [hY]; simp [branch_map, norm_inv, norm_pow]
    have h_r_bound_le_qy : 1 ≤ Y := by
      rw [tau_im_bound]
      have : ‖s‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg _) hs.2.le
      have h2 : 1 ≤ (‖s‖ ^ e)⁻¹ := one_le_inv₀ (by positivity) |>.2 this
      nlinarith
    have house_pow_le_pow_house : ‖s‖ ^ (2 * (((none : Option ℂ).elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ) : ℝ)) =
        (Y ^ m)⁻¹ := by
      rw [tau_im_bound]
      simp only [Option.elim]
      rw [show (2 : ℝ) * (((m : ℤ) * (e : ℤ) : ℤ) : ℝ) = ((2 * m * e : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, inv_pow, ← pow_mul, inv_pow, inv_inv, ← pow_mul]
      ring_nf
    rw [house_pow_le_pow_house]
    have y_le_p : 0 < Y := by linarith
    constructor
    · rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) m)
    · rw [one_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ y_le_p.le (by linarith) m)
  | some b =>
    refine ⟨((1 + (‖b‖ + 1) ^ 2) ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [punctured_ball_mem_iff] at hs
    simp only [Option.elim, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    have hb : ‖branch_map (some b) e s‖ ≤ ‖b‖ + 1 := by
      simp only [branch_map, Option.elim]
      calc ‖b + s ^ e‖ ≤ ‖b‖ + ‖s ^ e‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by
          rw [norm_pow]
          linarith [pow_le_one₀ (norm_nonneg s) hs.2.le (n := e)]
    constructor
    · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by nlinarith [norm_nonneg (branch_map (some b) e s)]) m)
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [norm_nonneg (branch_map (some b) e s)]))


lemma deriv_weight_function_continuous_on (β : Option ℂ) (e : ℕ) (r : ℝ) :
    ContinuousOn (fun s => ‖deriv (branch_map β e) s‖ ^ 2) (punctured_disk e r) := by
  refine ContinuousOn.congr (f := fun s => (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (adjusted_growth_exponent β e : ℝ))) ?_
    fun s _ => deriv_weight_function_norm_sq β e s
  exact continuousOn_const.mul
    (continuous_norm.continuousOn.rpow_const fun s hs => Or.inl (norm_ne_zero_iff.2 hs.1))

lemma lintegral_exp_deriv_weight_finite_iff {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) (β : Option ℂ)
    {σ : ℂ → X} {φ : X → ℝ} (h_phi_nonzero_2 : ContinuousOn (fun s => φ (σ s)) (punctured_disk e r)) {a : ℝ}
    (ha : log_growth_condition_height_bound_conjectures_3 σ φ a) :
    ∫⁻ s in punctured_disk e (r / 2), ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (branch_map β e) s‖ₑ ^ 2 < ⊤ ↔ -1 < a + adjusted_growth_exponent β e := by
  set W : ℂ → ℝ := fun s => Real.exp (φ (σ s)) * ‖deriv (branch_map β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (branch_map β e) s‖ₑ ^ 2 = ENNReal.ofReal (W s) := by
    intro s
    rw [hW, ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have w_continuous_on : ContinuousOn W (punctured_disk e r) :=
    (Real.continuous_exp.comp_continuousOn h_phi_nonzero_2).mul (deriv_weight_function_continuous_on β e r)
  obtain ⟨δ0, h_delta_nonneg, hc0⟩ := exp_composition_weight_cond ha
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min h_delta_nonneg one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have s_comp_c_eq : ultraproduct_valuation_hierarchy (min (min δ0 1) (r / 2)) W (2 * a + 2 * (adjusted_growth_exponent β e : ℝ)) :=
    (hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul (deriv_weight_function_satisfies_weight_cond β he _)
  exact (lintegral_annulus_punctured_ball_equiv he hδ hδ1 hδr w_continuous_on).trans ((weight_cond_lintegral_finite_iff hδ s_comp_c_eq).trans
    ⟨fun h => by linarith, fun h => by linarith⟩)

lemma nevanlinna_second_main_equivalence (l : entropy_admissibility) {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r)
    (β : Option ℂ) {σ : ℂ → X} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (punctured_disk e r))
    {ψ : X → ℝ} (psi_continuous_on : ContinuousOn (fun s => ψ (σ s)) (punctured_disk e r)) {φ : X → ℝ} (m : ℕ)
    (hψ : ∀ s ∈ punctured_disk e r, ψ (σ s) = φ (σ s) + m * Real.log (1 + ‖branch_map β e s‖ ^ 2))
    {a : ℤ} (ha : log_growth_condition_height_bound_conjectures_3 σ φ a) :
    ∫⁻ s in punctured_disk e (r / 2), ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (branch_map β e) s‖ₑ ^ 2 < ⊤ ↔
      bounded_order_at_origin F (a - adjusted_growth_exponent β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0) := by
  set N : ℤ := a - adjusted_growth_exponent β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 with hN
  set W : ℂ → ℝ := fun s => Real.exp (-ψ (σ s)) * ‖deriv (branch_map β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (branch_map β e) s‖ₑ ^ 2 = ENNReal.ofReal (‖F s‖ ^ 2 * W s) := by
    intro s
    rw [hW, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have w_continuous_on : ContinuousOn (fun s => ‖F s‖ ^ 2 * W s) (punctured_disk e r) :=
    (hF.continuousOn.norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn psi_continuous_on.neg).mul (deriv_weight_function_continuous_on β e r))
  obtain ⟨δ0, h_delta_nonneg, hc0⟩ := exp_composition_weight_cond (negate_x ha)
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min h_delta_nonneg one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have hsub : ∀ {δ : ℝ}, δ ≤ 1 → δ ≤ r / 2 → punctured_ball δ ⊆ punctured_disk e r := fun h1 h2 s hs => by
    have := punctured_ball_subset_annulus he h1 h2 hs
    exact ⟨this.1, this.2.trans (by linarith)⟩
  have s_comp_c_eq : ultraproduct_valuation_hierarchy (min (min δ0 1) (r / 2)) W ((-2 * N : ℤ) : ℝ) := by
    have h3 := ((hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul
      ((inverse_power_weight_cond β e m).mono hδ1)).mul (deriv_weight_function_satisfies_weight_cond β he (min (min δ0 1) (r / 2)))
    refine (h3.congr fun s hs => ?_).approx_eq_gamma ?_
    · show Real.exp (-φ (σ s)) * ((1 + ‖branch_map β e s‖ ^ 2) ^ m)⁻¹ *
          ‖deriv (branch_map β e) s‖ ^ 2 = Real.exp (-ψ (σ s)) * ‖deriv (branch_map β e) s‖ ^ 2
      rw [hψ s (hsub hδ1 hδr hs), neg_add, Real.exp_add, Real.exp_neg ((m : ℝ) * _),
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    · rw [hN]
      push_cast
      ring
  constructor
  · intro h
    exact weighted_lintegral_implies_growth_class l hδ N (hF.mono (hsub hδ1 hδr))
      ((weight_cond_norm_sq_equiv F s_comp_c_eq).1 ((lintegral_annulus_punctured_ball_equiv he hδ hδ1 hδr w_continuous_on).1 h))
  · intro h
    obtain ⟨K, δ', h_delta_prime_bound, hK⟩ := growth_class_implies_local_bound h
    have hm : 0 < min (min (min δ0 1) (r / 2)) δ' := lt_min hδ h_delta_prime_bound
    have hm1 : min (min (min δ0 1) (r / 2)) δ' ≤ 1 := (min_le_left _ _).trans hδ1
    have h_m_le_n : min (min (min δ0 1) (r / 2)) δ' ≤ r / 2 := (min_le_left _ _).trans hδr
    refine (lintegral_annulus_punctured_ball_equiv he hm hm1 h_m_le_n w_continuous_on).2 ((weight_cond_norm_sq_equiv F (s_comp_c_eq.mono (min_le_left _ _))).2
      (lintegral_bounded_finite fun s hs => hK s ?_))
    rw [punctured_ball_mem_iff] at hs ⊢
    exact ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩

end main_result_28

theorem main_result_28 : cond_implication_h := by
  intro l X _ C k β e σ r φ hC hE hφ
  obtain ⟨non_splitting_chain, -, -, -, -, -, top_val_eq⟩ := l.one_dim_chart_analytic X C k β e σ r hC hE
  obtain ⟨hpc, -, -, -, -, hcont, -, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 1 X C hC
  obtain ⟨hr, -, h_log_bound_10, -⟩ := hE
  have h_derivation_in : ∀ i, ContinuousOn (σ i) (punctured_disk (e i) r) := fun i => (h_log_bound_10 i).2.2.1
  have h_sigma_property : ∀ i, MapsTo (σ i) (punctured_disk (e i) r) C.Ω := fun i s hs => ((h_log_bound_10 i).2.2.2 s hs).1
  have hα : ContinuousOn C.α C.Ω := by
    have hn : Continuous fun v : complex_vector_main_multivariable_approximation 1 => squared_norm_sum_main_multivariable_approximation v :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2
    refine ContinuousOn.log (continuousOn_const.add (hn.comp_continuousOn hpc)) fun x _ => ?_
    have : 0 ≤ squared_norm_sum_main_multivariable_approximation (C.p x) := Finset.sum_nonneg fun i _ => by positivity
    linarith
  refine ⟨fun a ha => ?_, fun a m ha => ?_⟩
  · have hg : ContinuousOn (fun x => Real.toNNReal (Real.exp (φ x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    refine (top_val_eq _ hg).trans (forall_congr' fun i => ?_)
    exact main_result_28.lintegral_exp_deriv_weight_finite_iff (h_log_bound_10 i).1 hr (β i) (hφ.comp (h_derivation_in i) (h_sigma_property i)) (ha i)
  · ext f
    simp only [structure_with_polynomial_data.adjoin_element_reduction_mod_p, structure_with_polynomial_data.degree_submodule, growth_bounded_function_space, mem_ofPred_eq]
    refine and_congr_right fun hf => and_congr_right fun _ => ?_
    have hfc : ContinuousOn f C.Ω := hcont f hf
    have h_compact_support_3 : ContinuousOn (φ + (m : ℝ) • C.α) C.Ω := hφ.add (continuousOn_const.smul hα)
    have hg : ContinuousOn (fun x => Real.toNNReal (‖f x‖ ^ 2 *
        Real.exp (-(φ + (m : ℝ) • C.α) x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn
        ((hfc.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn h_compact_support_3.neg))
    have term_jfzvpa : C.top_val (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(φ + (m : ℝ) • C.α) x))) =
        C.top_val (fun x => ((Real.toNNReal (‖f x‖ ^ 2 *
          Real.exp (-(φ + (m : ℝ) • C.α) x)) : ℝ≥0) : ℝ≥0∞)) := by
      congr 1
      funext x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      rfl
    rw [term_jfzvpa]
    refine (top_val_eq _ hg).trans (forall_congr' fun i => ?_)
    refine main_result_28.nevanlinna_second_main_equivalence (σ := σ i) (ψ := φ + (m : ℝ) • C.α) (φ := φ) l
      (h_log_bound_10 i).1 hr (β i)
      (non_splitting_chain f i hf) (h_compact_support_3.comp (h_derivation_in i) (h_sigma_property i)) m
      (fun s hs => ?_) (ha i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, structure_with_polynomial_data.α, squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_one,
      ((h_log_bound_10 i).2.2.2 s hs).2]

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis
