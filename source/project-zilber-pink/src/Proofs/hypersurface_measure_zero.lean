import Mathlib
import Proofs.integrality_nullspace_patching

set_option autoImplicit false

noncomputable section

namespace almost_complex_lattice_automorphic.W

open MvPolynomial MeasureTheory

def slice_zero_set (e : ℕ) (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ) : Set (Fin e → ℂ) :=
  {x | ‖x‖ ≤ 1 ∧ ∃ s : ℂ, ‖s‖ ≤ η ∧ eval (x + Pi.single j s) p = 0}

theorem slice_zero_set_iff (e : ℕ) (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ) (x : Fin e → ℂ) :
    x ∈ slice_zero_set e p j η ↔ ‖x‖ ≤ 1 ∧ ∃ s : ℂ, ‖s‖ ≤ η ∧ eval (x + Pi.single j s) p = 0 :=
  Iff.rfl

theorem slice_zero_set_is_closed (e : ℕ) (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ) :
    IsClosed (slice_zero_set e p j η) := by
  have eval2_homogeneous_scaling_compatible_embedding_lifting : Continuous fun w : (Fin e → ℂ) × ℂ => (Pi.single j w.2 : Fin e → ℂ) := by
    refine continuous_pi fun i => ?_
    by_cases h : i = j
    · subst h; simpa using continuous_snd
    · simpa [Pi.single_eq_of_ne h] using continuous_const
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed {w : (Fin e → ℂ) × ℂ | ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ η ∧ eval (w.1 + Pi.single j w.2) p = 0} := by
    have h1 : IsClosed {w : (Fin e → ℂ) × ℂ | ‖w.1‖ ≤ 1} :=
      isClosed_le (continuous_norm.comp continuous_fst) continuous_const
    have h2 : IsClosed {w : (Fin e → ℂ) × ℂ | ‖w.2‖ ≤ η} :=
      isClosed_le (continuous_norm.comp continuous_snd) continuous_const
    have h3 : IsClosed {w : (Fin e → ℂ) × ℂ | eval (w.1 + Pi.single j w.2) p = 0} :=
      isClosed_eq ((MvPolynomial.continuous_eval (p := p)).comp (continuous_fst.add eval2_homogeneous_scaling_compatible_embedding_lifting)) continuous_const
    exact h1.inter (h2.inter h3)
  have hK : IsCompact {w : (Fin e → ℂ) × ℂ | ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ η ∧ eval (w.1 + Pi.single j w.2) p = 0} := by
    refine ((isCompact_closedBall (0 : Fin e → ℂ) 1).prod (isCompact_closedBall (0 : ℂ) η)).of_isClosed_subset nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation ?_
    rintro w ⟨h1, h2, -⟩
    exact ⟨by simpa using h1, by simpa using h2⟩
  have heq : slice_zero_set e p j η =
      Prod.fst '' {w : (Fin e → ℂ) × ℂ | ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ η ∧ eval (w.1 + Pi.single j w.2) p = 0} := by
    ext x
    rw [slice_zero_set_iff]
    constructor
    · rintro ⟨hx, s, hs, h0⟩
      exact ⟨(x, s), ⟨hx, hs, h0⟩, rfl⟩
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1, w.2, h2, h3⟩
  rw [heq]
  exact (hK.image continuous_fst).isClosed

theorem insertNth_add_single (n : ℕ) (j : Fin (n + 1)) (y s : ℂ) (x' : Fin n → ℂ) :
    (Fin.insertNth j y x' : Fin (n + 1) → ℂ) + Pi.single j s = Fin.insertNth j (y + s) x' := by
  ext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp
  · simp

theorem cons_cycleRange_eq_insertNth (n : ℕ) (j : Fin (n + 1)) (y : ℂ) (x' : Fin n → ℂ) :
    (Fin.cons y x' : Fin (n + 1) → ℂ) ∘ (Fin.cycleRange j) = Fin.insertNth j y x' := by
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp [Fin.cycleRange_self]
  · simp [Fin.cycleRange_succAbove]

theorem hypersurface_measure_zero (n : ℕ) : ∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 →
    volume {x : Fin n → ℂ | eval x f = 0} = 0 := by
  induction n with
  | zero =>
    intro f hf
    have h2 := MvPolynomial.eq_C_of_isEmpty f
    have h0 : {x : Fin 0 → ℂ | eval x f = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hf ?_
      have hx' : eval x f = 0 := hx
      rw [h2, eval_C] at hx'
      rw [h2, hx', C_0]
    rw [h0, measure_empty]
  | succ n ih =>
    intro f hf
    classical
    have hφ := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    have hcons : ∀ w : ℂ × (Fin n → ℂ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm w = Fin.cons w.1 w.2 := by
      intro w
      simp [MeasurableEquiv.piFinSuccAbove]
      try rfl
    have digit_weighted_surjective : MeasurableSet {x : Fin (n + 1) → ℂ | eval x f = 0} :=
      (isClosed_eq (MvPolynomial.continuous_eval (p := f)) continuous_const).measurableSet
    have h_measurable_set : MeasurableSet
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm ⁻¹'
          {x : Fin (n + 1) → ℂ | eval x f = 0}) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm.measurable digit_weighted_surjective
    have hP : finSuccEquiv ℂ n f ≠ 0 := fun h =>
      hf ((finSuccEquiv ℂ n).injective (h.trans (map_zero _).symm))
    have hlc : (finSuccEquiv ℂ n f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP
    have hae : ∀ᵐ x' ∂(volume : Measure (Fin n → ℂ)),
        volume ((fun y : ℂ => (y, x')) ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm ⁻¹'
          {x : Fin (n + 1) → ℂ | eval x f = 0})) = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ih _ hlc)] with x' hx'
      have hx'' : eval x' (finSuccEquiv ℂ n f).leadingCoeff ≠ 0 := hx'
      have hq : Polynomial.map (eval x') (finSuccEquiv ℂ n f) ≠ 0 := by
        intro h
        apply hx''
        have h1 := congrArg (fun g => Polynomial.coeff g (finSuccEquiv ℂ n f).natDegree) h
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
        exact h1
      refine measure_mono_null (t := ((Polynomial.map (eval x') (finSuccEquiv ℂ n f)).roots.toFinset : Set ℂ))
        ?_ (Finset.measure_zero _ _)
      intro y hy
      have hy' : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm (y, x') ∈
          {x : Fin (n + 1) → ℂ | eval x f = 0} := hy
      rw [hcons] at hy'
      have h_destructured_3 : eval (Fin.cons y x' : Fin (n + 1) → ℂ) f = 0 := hy'
      rw [eval_eq_eval_mv_eval'] at h_destructured_3
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hq).2 h_destructured_3
    calc volume {x : Fin (n + 1) → ℂ | eval x f = 0}
        = volume ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm ⁻¹'
            {x : Fin (n + 1) → ℂ | eval x f = 0}) :=
          ((MeasurePreserving.symm _ hφ).measure_preimage_equiv _).symm
      _ = ∫⁻ x' : Fin n → ℂ, volume ((fun y : ℂ => (y, x')) ⁻¹'
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm ⁻¹'
              {x : Fin (n + 1) → ℂ | eval x f = 0})) := by
          rw [Measure.volume_eq_prod, Measure.prod_apply_symm h_measurable_set]
      _ = 0 := by
          rw [lintegral_congr_ae hae]
          simp

theorem instance_patching_and_fixed_points : zero_set_measure_bound := by
  intro e p j η hp
  cases e with
  | zero => exact j.elim0
  | succ n =>
  classical
  show volume (slice_zero_set (n + 1) p j η) ≤ _
  rcases lt_or_ge η 0 with hη | hη
  · have h_poly_coeff_nonneg : slice_zero_set (n + 1) p j η = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun x hx => by
        obtain ⟨-, s, hs, -⟩ := (slice_zero_set_iff _ _ _ _ x).1 hx
        linarith [norm_nonneg s]
    rw [h_poly_coeff_nonneg, measure_empty]
    exact zero_le
  have hφ := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j
  have h_algebraic_indep_2 : ∀ w : ℂ × (Fin n → ℂ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm w = Fin.insertNth j w.1 w.2 := by
    intro w
    simp [MeasurableEquiv.piFinSuccAbove]
    try rfl
  have h_key_result_3 : MeasurableSet (slice_zero_set (n + 1) p j η) := (slice_zero_set_is_closed (n + 1) p j η).measurableSet
  have measurable_set_h : MeasurableSet
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm ⁻¹' slice_zero_set (n + 1) p j η) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm.measurable h_key_result_3
  have hint : volume (slice_zero_set (n + 1) p j η) = ∫⁻ x' : Fin n → ℂ, volume ((fun y : ℂ => (y, x')) ⁻¹'
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm ⁻¹' slice_zero_set (n + 1) p j η)) := by
    rw [← Measure.prod_apply_symm measurable_set_h, ← Measure.volume_eq_prod,
      (MeasurePreserving.symm _ hφ).measure_preimage_equiv]
  have hp' : rename (Fin.cycleRange j) p ≠ 0 := fun h =>
    hp (rename_injective _ (Fin.cycleRange j).injective (h.trans (map_zero _).symm))
  have hP : finSuccEquiv ℂ n (rename (Fin.cycleRange j) p) ≠ 0 := fun h =>
    hp' ((finSuccEquiv ℂ n).injective (h.trans (map_zero _).symm))
  have hlc : (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p)).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.2 hP
  have hq : ∀ (y : ℂ) (x' : Fin n → ℂ),
      (Polynomial.map (eval x') (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p))).eval y =
        eval (Fin.insertNth j y x') p := by
    intro y x'
    rw [← eval_eq_eval_mv_eval', eval_rename, cons_cycleRange_eq_insertNth]
  have hq_bound : ∀ x' : Fin n → ℂ,
      (Polynomial.map (eval x') (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p))).natDegree ≤ p.totalDegree :=
    fun x' => Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv _).le.trans
      ((degreeOf_le_totalDegree _ 0).trans (totalDegree_rename_le _ _)))
  have hπ : (NNReal.pi : ENNReal) ≤ 4 := by
    have h4 : NNReal.pi ≤ 4 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_real_pi]
      have := Real.pi_le_four
      push_cast
      linarith
    exact_mod_cast h4
  set c : ENNReal := (p.totalDegree : ENNReal) * (ENNReal.ofReal η ^ 2 * NNReal.pi) with hc
  have hbound : ∀ᵐ x' ∂(volume : Measure (Fin n → ℂ)),
      volume ((fun y : ℂ => (y, x')) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm ⁻¹' slice_zero_set (n + 1) p j η)) ≤
        (Metric.closedBall (0 : Fin n → ℂ) 1).indicator (fun _ => c) x' := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hypersurface_measure_zero n _ hlc)] with x' hx'
    have hx'' : eval x' (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p)).leadingCoeff ≠ 0 := hx'
    have h_q_ne_zero_2 : Polynomial.map (eval x') (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p)) ≠ 0 := by
      intro h
      apply hx''
      have h1 := congrArg (fun g => Polynomial.coeff g
        (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p)).natDegree) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
      exact h1
    have h_diff_on : (fun y : ℂ => (y, x')) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm ⁻¹' slice_zero_set (n + 1) p j η) ⊆
        {y | ‖x'‖ ≤ 1 ∧ y ∈ ⋃ r ∈ (Polynomial.map (eval x')
          (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p))).roots.toFinset, Metric.closedBall r η} := by
      intro y hy
      have hy' : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm (y, x') ∈
          slice_zero_set (n + 1) p j η := hy
      rw [h_algebraic_indep_2, slice_zero_set_iff] at hy'
      obtain ⟨hn, s, hs, h0⟩ := hy'
      refine ⟨?_, ?_⟩
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
        have := (norm_le_pi_norm (Fin.insertNth j y x' : Fin (n + 1) → ℂ) (j.succAbove k)).trans hn
        simpa using this
      · rw [insertNth_add_single, ← hq] at h0
        refine Set.mem_iUnion₂.2 ⟨y + s, ?_, ?_⟩
        · rw [Multiset.mem_toFinset]
          exact (Polynomial.mem_roots h_q_ne_zero_2).2 h0
        · rw [Metric.mem_closedBall, dist_eq_norm]
          simpa using hs
    by_cases hx1 : ‖x'‖ ≤ 1
    · rw [Set.indicator_of_mem (by simpa using hx1)]
      calc volume ((fun y : ℂ => (y, x')) ⁻¹'
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm ⁻¹' slice_zero_set (n + 1) p j η))
          ≤ volume (⋃ r ∈ (Polynomial.map (eval x')
              (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p))).roots.toFinset, Metric.closedBall r η) :=
            measure_mono fun y hy => (h_diff_on hy).2
        _ ≤ ∑ r ∈ (Polynomial.map (eval x')
              (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p))).roots.toFinset,
              volume (Metric.closedBall r η) := measure_biUnion_finset_le _ _
        _ = ((Polynomial.map (eval x')
              (finSuccEquiv ℂ n (rename (Fin.cycleRange j) p))).roots.toFinset.card : ENNReal) *
              (ENNReal.ofReal η ^ 2 * NNReal.pi) := by
            simp [Complex.volume_closedBall, Finset.sum_const, nsmul_eq_mul]
        _ ≤ c := by
            rw [hc]
            gcongr
            exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hq_bound x'))
    · have hempty : (fun y : ℂ => (y, x')) ⁻¹'
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm ⁻¹' slice_zero_set (n + 1) p j η) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun y hy => hx1 (h_diff_on hy).1
      rw [hempty, measure_empty]
      exact zero_le
  have hball : volume (Metric.closedBall (0 : Fin n → ℂ) 1) = (NNReal.pi : ENNReal) ^ n := by
    rw [volume_pi_closedBall _ zero_le_one]
    simp
  have hR : ENNReal.ofReal (4 ^ (n + 1) * (p.totalDegree : ℝ) * η ^ 2) =
      4 ^ (n + 1) * (p.totalDegree : ENNReal) * ENNReal.ofReal η ^ 2 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow hη, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [hR, hint]
  calc ∫⁻ x' : Fin n → ℂ, volume ((fun y : ℂ => (y, x')) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) j).symm ⁻¹' slice_zero_set (n + 1) p j η))
      ≤ ∫⁻ x' : Fin n → ℂ, (Metric.closedBall (0 : Fin n → ℂ) 1).indicator (fun _ => c) x' :=
        lintegral_mono_ae hbound
    _ = c * volume (Metric.closedBall (0 : Fin n → ℂ) 1) :=
        lintegral_indicator_const Metric.isClosed_closedBall.measurableSet c
    _ = (p.totalDegree : ENNReal) * ENNReal.ofReal η ^ 2 * ((NNReal.pi : ENNReal) * (NNReal.pi : ENNReal) ^ n) := by
        rw [hball, hc]; ring
    _ ≤ (p.totalDegree : ENNReal) * ENNReal.ofReal η ^ 2 * (4 * 4 ^ n) := by gcongr
    _ = 4 ^ (n + 1) * (p.totalDegree : ENNReal) * ENNReal.ofReal η ^ 2 := by ring

end almost_complex_lattice_automorphic.W
