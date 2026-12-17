module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace entropy_decomposition_determinant.lp2_nonneg_cone_analysis
variable {n : Measure ℝ} [IsFiniteMeasure n]

theorem nonneg_integral_implies_ae_nonneg_lp2_nonneg_cone_analysis_3 {g : ℝ → ℝ} (hg : Integrable g n)
    (h : ∀ s t, s ≤ t → 0 ≤ ∫ x in Ioc s t, g x ∂n) :
    0 ≤ᵐ[n] g := by
  have h_card_icc : ∀ a b, a ≤ b → 0 ≤ ∫ x in Icc a b, g x ∂n := by
    intro a b hab
    have hk (k : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := k)
    have hI : (⋂ k : ℕ, Ioc (a - 1 / ((k : ℝ) + 1)) b) = Icc a b := by
      ext x
      simp only [mem_iInter, mem_Ioc, mem_Icc]
      refine ⟨fun hx => ⟨le_of_not_gt fun hxa => (exists_nat_one_div_lt (sub_pos.2 hxa)).elim
        fun k hk => by linarith [(hx k).1], (hx 0).2⟩,
        fun hx k => ⟨by linarith [hx.1, hk k], hx.2⟩⟩
    have hlim := tendsto_setIntegral_of_antitone
      (s := fun k : ℕ => Ioc (a - 1 / ((k : ℝ) + 1)) b) (fun _ => measurableSet_Ioc)
      (fun i j hij => Ioc_subset_Ioc_left (by gcongr)) ⟨0, hg.integrableOn⟩
    rw [hI] at hlim
    exact ge_of_tendsto' hlim fun k => h _ _ (by linarith [hk k])
  filter_upwards [(Besicovitch.vitaliFamily n).ae_tendsto_average hg.locallyIntegrable] with x hx
  refine ge_of_tendsto (hx.comp (Besicovitch.tendsto_filterAt n x)) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply, Real.closedBall_eq_Icc, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (h_card_icc _ _ (by linarith))

def lift_equiv (n : Measure ℝ) [IsFiniteMeasure n] {S : Set ℝ} (hS : MeasurableSet S) : Lp ℝ 2 n :=
  indicatorConstLp 2 hS (measure_ne_top n S) 1

theorem inner_product_indicator_integral {S : Set ℝ} (hS : MeasurableSet S) (g : Lp ℝ 2 n) :
    ⟪lift_equiv n hS, g⟫_ℝ = ∫ x in S, g x ∂n :=
  L2.inner_indicatorConstLp_one hS _ g

theorem closed_cone_contains_ae_nonneg {C : Set (Lp ℝ 2 n)} (hc : IsClosed C) (bound_add_diophantine_approximation_bounds_7 : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C)
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℝ≥0), ∀ f ∈ C, (c : ℝ) • f ∈ C)
    (hI : ∀ s t, s ≤ t → lift_equiv n (measurableSet_Ioc (a := s) (b := t)) ∈ C) {f : Lp ℝ 2 n}
    (hf : 0 ≤ᵐ[n] f) :
    f ∈ C := by
  by_contra hfC
  obtain ⟨L, u, h_local_bound, huf⟩ := geometric_hahn_banach_closed_point
    (fun a ha b hb s t hs ht _ => bound_add_diophantine_approximation_bounds_7 _ (aeval_scaling_homogeneous_norm_and_integral_dependence ⟨s, hs⟩ a ha) _ (aeval_scaling_homogeneous_norm_and_integral_dependence ⟨t, ht⟩ b hb)) hc hfC
  have hu : 0 < u := by simpa using h_local_bound _ (aeval_scaling_homogeneous_norm_and_integral_dependence 0 _ (hI 0 0 le_rfl))
  have hle : ∀ c ∈ C, L c ≤ 0 := fun c h_witness_76 => not_lt.1 fun hpos =>
    (h_local_bound _ (aeval_scaling_homogeneous_norm_and_integral_dependence ⟨u / L c, (div_pos hu hpos).le⟩ c h_witness_76)).ne
      (by rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hpos.ne')
  set g := (InnerProductSpace.toDual ℝ (Lp ℝ 2 n)).symm L
  have g_in_closure : ∀ x, L x = ⟪g, x⟫_ℝ := fun x => InnerProductSpace.toDual_symm_apply.symm
  have hg : 0 ≤ᵐ[n] fun x => -g x :=
    nonneg_integral_implies_ae_nonneg_lp2_nonneg_cone_analysis_3 ((Lp.memLp g).integrable one_le_two).neg fun s t hst => by
      simpa [g_in_closure, real_inner_comm _ g, inner_product_indicator_integral, integral_neg] using hle _ (hI s t hst)
  rw [g_in_closure, L2.inner_def] at huf
  refine huf.not_ge ((integral_nonpos_of_ae ?_).trans hu.le)
  filter_upwards [hg, hf] with x h1 h2
  simp at h1 h2 ⊢
  nlinarith

def good_sequence_properties (n : Measure ℝ) (φ : ℝ → ℝ) : Prop := MemLp φ 2 n ∧ 0 ≤ᵐ[n] φ

namespace good_sequence_properties
variable {φ ψ : ℝ → ℝ}
omit [IsFiniteMeasure n] in
theorem smul (h : good_sequence_properties n φ) (c : ℝ≥0) : good_sequence_properties n fun x => c * φ x :=
  ⟨h.1.const_mul _, h.2.mono fun _ hx => mul_nonneg c.2 hx⟩
omit [IsFiniteMeasure n] in
theorem sub_2 (h : good_sequence_properties n φ) (h' : good_sequence_properties n ψ) (hle : ψ ≤ᵐ[n] φ) : good_sequence_properties n fun x => φ x - ψ x :=
  ⟨h.1.sub h'.1, hle.mono fun _ hx => sub_nonneg.2 hx⟩
omit [IsFiniteMeasure n] in
theorem pred_dom_indicator (h : good_sequence_properties n φ) {S : Set ℝ} (hS : MeasurableSet S) : good_sequence_properties n (S.indicator φ) :=
  ⟨h.1.indicator hS, h.2.mono fun _ hx => indicator_apply_nonneg fun _ => hx⟩
omit [IsFiniteMeasure n] in
theorem product_gamma_integrable (h : good_sequence_properties n φ) (h' : good_sequence_properties n ψ) : Integrable (fun x => φ x * ψ x) n :=
  h.1.integrable_mul h'.1
theorem smooth_function_integrable (h : good_sequence_properties n φ) : Integrable φ n := h.1.integrable one_le_two
theorem bounded_lp2_nonneg_algebraic_closure (hm : Measurable φ) (C : ℝ) (h : ∀ᵐ x ∂n, 0 ≤ φ x ∧ φ x ≤ C) : good_sequence_properties n φ :=
  ⟨MemLp.of_bound hm.aestronglyMeasurable C
    (h.mono fun _ hx => (Real.norm_of_nonneg hx.1).trans_le hx.2), h.mono fun _ hx => hx.1⟩
theorem const {c : ℝ} (hc : 0 ≤ c) : good_sequence_properties n fun _ => c := ⟨memLp_const c, ae_of_all _ fun _ => hc⟩
end good_sequence_properties

theorem local_to_global_bound_lp2_nonneg_cone_analysis {lo hi δ ε : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (bound_add_diophantine_approximation_bounds_7 : ∀ φ ψ χ, good_sequence_properties n φ → good_sequence_properties n ψ → good_sequence_properties n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ t ∈ Icc lo hi, ∀ ψ, good_sequence_properties n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ ε * ∫ x, ψ x ∂n)
    {ψ : ℝ → ℝ} (hψ : good_sequence_properties n ψ) : F ψ ≤ ε * ∫ x, ψ x ∂n := by
  have key (m : ℕ) : ∀ ψ, good_sequence_properties n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ≤ lo + m * δ) →
      F ψ ≤ ε * ∫ x, ψ x ∂n := by
    induction m with
    | zero =>
      intro ψ hψ hsup
      refine hloc lo ⟨le_rfl, hlo⟩ ψ hψ ?_
      filter_upwards [hs, hsup] with x hx h0 kernel_nonzero
      exact ⟨by linarith [hx.1], by simpa using h0 kernel_nonzero⟩
    | succ m ih =>
      intro ψ hψ hsup
      have hS : MeasurableSet (Iic (lo + m * δ)) := measurableSet_Iic
      have h1 := ih _ (hψ.pred_dom_indicator hS) (ae_of_all _ fun x hx => (indicator_apply_ne_zero.1 hx).1)
      have h2 := hloc (min (lo + (m + 1) * δ) hi)
        ⟨le_min (le_add_of_nonneg_right (by positivity)) hlo, min_le_right _ _⟩ _
        (hψ.pred_dom_indicator hS.compl) (by
          filter_upwards [hs, hsup] with x hx h0 kernel_nonzero
          obtain ⟨hxS, kernel_nonzero⟩ := indicator_apply_ne_zero.1 kernel_nonzero
          exact ⟨by linarith [min_le_left (lo + (m + 1) * δ) hi, not_le.1 hxS],
            le_min (by simpa using h0 kernel_nonzero) hx.2⟩)
      have := bound_add_diophantine_approximation_bounds_7 _ _ _ (hψ.pred_dom_indicator hS) (hψ.pred_dom_indicator hS.compl) hψ
        fun x => (indicator_self_add_compl_apply _ ψ x).symm
      simp only [integral_indicator hS, integral_indicator hS.compl] at h1 h2
      rw [← integral_add_compl hS hψ.smooth_function_integrable]
      linarith
  obtain ⟨m, hm⟩ := exists_nat_ge ((hi - lo) / δ)
  exact key m ψ hψ (hs.mono fun x hx _ => by linarith [hx.2, (div_le_iff₀ hδ).1 hm])

theorem local_bound_implies_nonpos {lo hi δ₀ C : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ₀) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (bound_add_diophantine_approximation_bounds_7 : ∀ φ ψ χ, good_sequence_properties n φ → good_sequence_properties n ψ → good_sequence_properties n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ δ ∈ Ioo 0 δ₀, ∀ t ∈ Icc lo hi, ∀ ψ, good_sequence_properties n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ C * δ * ∫ x, ψ x ∂n) {ψ : ℝ → ℝ} (hψ : good_sequence_properties n ψ) : F ψ ≤ 0 := by
  refine ge_of_tendsto (((by fun_prop : Continuous fun δ : ℝ => C * δ * ∫ x, ψ x ∂n).tendsto'
    0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun δ h_delta_prime_bound =>
      local_to_global_bound_lp2_nonneg_cone_analysis hlo h_delta_prime_bound.1 hs F bound_add_diophantine_approximation_bounds_7 (hloc δ h_delta_prime_bound) hψ)

end entropy_decomposition_determinant.lp2_nonneg_cone_analysis
