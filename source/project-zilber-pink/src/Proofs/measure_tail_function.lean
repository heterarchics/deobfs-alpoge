module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence

theorem bounded_open_cover_existence {F : ℝ → ℝ} {M : ℝ} (anti : Antitone F)
    (left : ∀ a, ContinuousWithinAt F (Iic a) a)
    (top : Tendsto F atTop (𝓝 0)) (bdd : ∀ a, F a ≤ M) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ a, μ.real (Ici a) = F a := by
  have nonneg : ∀ a, 0 ≤ F a := fun a => anti.le_of_tendsto top a
  let G : StieltjesFunction ℝ :=
    { toFun := fun x => F (-x)
      mono' := fun x y h => anti (neg_le_neg h)
      right_continuous' := fun x =>
        (left (-x)).comp continuous_neg.continuousWithinAt fun y hy => neg_le_neg hy }
  have hG : Tendsto G atBot (𝓝 0) := top.comp tendsto_neg_atBot_atTop
  have := G.isFiniteMeasure_of_forall_abs_le (C := M) fun x =>
    (abs_of_nonneg (nonneg (-x))).trans_le (bdd _)
  refine ⟨G.measure.map (fun x => -x), inferInstance, fun a => ?_⟩
  rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici]
  simp [G.measure_Iic hG, nonneg, G]

theorem existence_approximate_bound {Ω : Type*} [MeasurableSpace Ω] {E : ℚ → Set Ω}
    (hE : ∀ q, MeasurableSet (E q)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ ∀ ω, (∀ q q', q ≤ q' → ω ∈ E q' → ω ∈ E q) →
      (∃ q, ω ∈ E q) → (∃ q, ω ∉ E q) →
      ∀ q : ℚ, (ω ∈ E q → q ≤ Y ω) ∧ (q < Y ω → ω ∈ E q) := by
  classical
  let S : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ E q then ((q : ℝ) : EReal) else ⊥
  refine ⟨fun ω => (S ω).toReal,
    (Measurable.iSup fun q => .ite (hE q) measurable_const measurable_const).ereal_toReal,
    fun ω mono ⟨q₀, h₀⟩ ⟨q₁, h₁⟩ q => ?_⟩
  have rational_lower_bound : ∀ q : ℚ, ω ∈ E q → ((q : ℝ) : EReal) ≤ S ω := fun q h =>
    le_iSup_of_le q (by simp [h])
  have s_le_t_pow : S ω ≤ ((q₁ : ℝ) : EReal) := iSup_le fun q => by
    split_ifs with h
    · exact EReal.coe_le_coe_iff.2 (Rat.cast_le.2 (not_le.1 fun hq => h₁ (mono _ _ hq h)).le)
    · exact bot_le
  have key : ((S ω).toReal : EReal) = S ω :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) s_le_t_pow)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (rational_lower_bound q₀ h₀))
  refine ⟨fun h => EReal.coe_le_coe_iff.1 (key ▸ rational_lower_bound q h), fun h => ?_⟩
  obtain ⟨q', hq'⟩ := lt_iSup_iff.1 (key ▸ EReal.coe_lt_coe_iff.2 h : ((q : ℝ) : EReal) < S ω)
  split_ifs at hq' with hm
  exacts [mono _ _ (Rat.cast_le.1 (EReal.coe_lt_coe_iff.1 hq').le) hm, absurd hq' not_lt_bot]

def equiv_extension_preserves_injectivity : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsFiniteMeasure equiv_extension_preserves_injectivity := ⟨by simp [equiv_extension_preserves_injectivity]⟩

theorem uniform_measure_tail_below_one {c : ℝ≥0∞} (hc : c ≤ 1) : equiv_extension_preserves_injectivity {u | ENNReal.ofReal u < c} = c := by
  lift c to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hc
  have h_set_eq_singleton : {u : ℝ | ENNReal.ofReal u < c} ∩ Ioo 0 1 = Ioo 0 (c : ℝ) := by
    have : (c : ℝ) ≤ 1 := mod_cast hc
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff']
    grind
  rw [equiv_extension_preserves_injectivity, Measure.restrict_apply' measurableSet_Ioo, h_set_eq_singleton, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_coe_nnreal]

def derivative_region (m μ : Measure ℝ) : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv μ p.1}

theorem measurableSet_coupling_set (m μ : Measure ℝ) : MeasurableSet (derivative_region m μ) :=
  measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((Measure.measurable_rnDeriv m μ).comp measurable_fst)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem product_measure_slice_equals_m {m : Measure ℝ} (h : m ≤ μ) {A : Set ℝ} (hA : MeasurableSet A) :
    μ.prod equiv_extension_preserves_injectivity (A ×ˢ univ ∩ derivative_region m μ) = m A := by
  have := isFiniteMeasure_of_le μ h
  rw [Measure.prod_apply ((hA.prod MeasurableSet.univ).inter (measurableSet_coupling_set m μ)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) A,
    ← lintegral_indicator hA]
  refine lintegral_congr_ae ((Measure.rnDeriv_le_one_of_le h).mono fun x hx => ?_)
  by_cases hx' : x ∈ A <;> simp [hx', derivative_region, uniform_measure_tail_below_one hx]

theorem graph_set_monotone_in_measure {m m' : Measure ℝ} (h : m ≤ m') (h' : m' ≤ μ) :
    ∀ᵐ p ∂μ.prod equiv_extension_preserves_injectivity, p ∈ derivative_region m μ → p ∈ derivative_region m' μ := by
  have := isFiniteMeasure_of_le μ h'
  have := isFiniteMeasure_of_le μ (h.trans h')
  have hle : m.rnDeriv μ ≤ᵐ[μ] m'.rnDeriv μ :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv m μ)
      fun s hs _ => by
        rw [Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (h.trans h')) hs,
          Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le h') hs]
        exact h s
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hle] with p hp hm
  exact (show _ < _ from hm).trans_le hp

theorem exists_valid_set_orthogonality {m : ℝ → Measure ℝ} (le : ∀ b, m b ≤ μ) (anti : Antitone m)
    (low : ∀ t, (∀ b, m b univ ≤ t) → μ univ ≤ t) (high : ∀ t, (∀ b, t ≤ m b univ) → t = 0) :
    ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A → ∀ b,
      m b A ≤ ν (A ×ˢ Ici b) ∧ ∀ c < b, ν (A ×ˢ Ici b) ≤ m c A := by
  classical
  set P := μ.prod equiv_extension_preserves_injectivity with hP
  let F : ℚ → Set (ℝ × ℝ) := fun q => ⋃ q' : ℚ, ⋃ (_ : q ≤ q'), derivative_region (m q') μ
  have hF : ∀ q, MeasurableSet (F q) := fun q =>
    .iUnion fun q' => .iUnion fun _ => measurableSet_coupling_set _ _
  have isderm_implies_vanishing : ∀ p q, p ∈ F q ↔ ∃ q' : ℚ, q ≤ q' ∧ p ∈ derivative_region (m q') μ := fun p q => by simp [F]
  have monotonicity_complexity_bound : ∀ p (q q' : ℚ), q ≤ q' → p ∈ F q' → p ∈ F q := fun p q q' hq h =>
    (isderm_implies_vanishing p q).2 (((isderm_implies_vanishing p q').1 h).imp fun r ⟨hr, hpr⟩ => ⟨hq.trans hr, hpr⟩)
  have hE : ∀ x : ℝ, ∀ᵐ p ∂P, ∀ q : ℚ, x ≤ q → p ∈ derivative_region (m q) μ → p ∈ derivative_region (m x) μ :=
    fun x => ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun h => graph_set_monotone_in_measure (anti h) (le x)
  have h_k_exists_3 : ∀ x : ℝ, ∀ᵐ p ∂P, ∀ q : ℚ, (q : ℝ) ≤ x → p ∈ derivative_region (m x) μ →
      p ∈ derivative_region (m q) μ :=
    fun x => ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun h => graph_set_monotone_in_measure (anti h) (le q)
  have h_one_le_prod : ∀ x : ℝ, P (derivative_region (m x) μ) = m x univ := fun x => by
    simpa using product_measure_slice_equals_m (le x) MeasurableSet.univ
  have diag_conjugator_low_eigenvalue : ∀ᵐ p ∂P, ∃ q, p ∈ F q := by
    have hμ : μ univ ≤ ⨆ q : ℚ, m q univ := low _ fun b =>
      (exists_rat_lt b).elim fun q hq => le_iSup_of_le q (anti hq.le univ)
    have hq : ∀ q : ℚ, P {p | ¬∃ q, p ∈ F q} ≤ μ univ - m q univ := fun q => by
      calc P {p | ¬∃ q, p ∈ F q} ≤ P (derivative_region (m q) μ)ᶜ :=
            measure_mono fun p hp h => hp ⟨q, (isderm_implies_vanishing p q).2 ⟨q, le_rfl, h⟩⟩
        _ = μ univ - m q univ := by
          rw [measure_compl (measurableSet_coupling_set _ _) (measure_ne_top _ _), h_one_le_prod, hP,
            ← univ_prod_univ, Measure.prod_prod]
          simp [equiv_extension_preserves_injectivity]
    rw [ae_iff, ← nonpos_iff_eq_zero]
    calc P {p | ¬∃ q, p ∈ F q} ≤ ⨅ q : ℚ, (μ univ - m q univ) := le_iInf hq
      _ = μ univ - ⨆ q : ℚ, m q univ := (ENNReal.sub_iSup (measure_ne_top _ _)).symm
      _ = 0 := tsub_eq_zero_of_le hμ
  have h_pow_bound_14 : ∀ᵐ p ∂P, ∃ q, p ∉ F q := by
    have h0 : (⨅ q : ℚ, m q univ) = 0 := high _ fun b =>
      (exists_rat_gt b).elim fun q hq => iInf_le_of_le q (anti hq.le univ)
    have hFE : ∀ q : ℚ, P (F q) ≤ m q univ := fun q => (h_one_le_prod q).le.trans' <| measure_mono_ae <|
      (hE q).mono fun p hp h => ((isderm_implies_vanishing p q).1 h).elim fun q' ⟨hq', h'⟩ => hp q' (mod_cast hq') h'
    rw [ae_iff, ← nonpos_iff_eq_zero, ← h0]
    exact le_iInf fun q => (hFE q).trans' (measure_mono fun p hp => not_not.1 fun h => hp ⟨q, h⟩)
  obtain ⟨Y, hY, shift_invariance_2⟩ := existence_approximate_bound hF
  refine ⟨P.map fun p => (p.1, Y p), inferInstance, fun A hA b => ?_⟩
  rw [Measure.map_apply (measurable_fst.prodMk hY) (hA.prod measurableSet_Ici)]
  refine ⟨(product_measure_slice_equals_m (le b) hA).ge.trans (measure_mono_ae ?_),
    fun c hc => (measure_mono_ae ?_).trans (product_measure_slice_equals_m (le c) hA).le⟩
  · filter_upwards [diag_conjugator_low_eigenvalue, h_pow_bound_14, h_k_exists_3 b] with p h1 h2 h3 hp
    exact ⟨hp.1.1, le_of_forall_rat_lt_imp_le fun q hq =>
      (shift_invariance_2 p (monotonicity_complexity_bound p) h1 h2 q).1 ((isderm_implies_vanishing p q).2 ⟨q, le_rfl, h3 q hq.le hp.2⟩)⟩
  · filter_upwards [diag_conjugator_low_eigenvalue, h_pow_bound_14, hE c] with p h1 h2 h3 hp
    obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn hc
    obtain ⟨q', hq', hp'⟩ := (isderm_implies_vanishing p q).1 ((shift_invariance_2 p (monotonicity_complexity_bound p) h1 h2 q).2 (norm_inv_two_rat_le_one.trans_le hp.2))
    exact ⟨⟨hp.1, mem_univ _⟩, h3 q' (integral_valued_implies_bounded_denominator.le.trans (by exact_mod_cast hq')) hp'⟩

end entropy_decomposition_determinant.step_function_convergence
