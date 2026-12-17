module

public import Proofs.step_function_distance

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.decay_step_function
open valued_lattice valued_complete_lattice

structure decays_at_infinity_with_integrable_weight (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem decays_at_infinity_with_integrable_weight.integrable_zero_2 : decays_at_infinity_with_integrable_weight fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem decays_at_infinity_with_integrable_weight.add {u w : ℝ → ℝ} (hu : decays_at_infinity_with_integrable_weight u) (hw : decays_at_infinity_with_integrable_weight w) : decays_at_infinity_with_integrable_weight fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨r', hr'⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r r', ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r r'))).add
    (hr'.mono_set (Ioi_subset_Ioi (le_max_right r r')))

theorem decays_at_infinity_with_integrable_weight.small_scalar_mul {w : ℝ → ℝ} (hw : decays_at_infinity_with_integrable_weight w) (C : ℝ) : decays_at_infinity_with_integrable_weight fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  exact ⟨by simpa using hw.lim.const_mul C, r, by simp only [mul_left_comm]; exact hr.const_mul C⟩

theorem decays_at_infinity_with_integrable_weight.bounded_div_instance {w : ℝ → ℝ} (hw : decays_at_infinity_with_integrable_weight w) {k : ℝ} (hk : 0 < k) : decays_at_infinity_with_integrable_weight fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun t => t * w t) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  field_simp

theorem decays_at_infinity_with_integrable_weight.integrable_on_positive_ray {v w : ℝ → ℝ} (hw : decays_at_infinity_with_integrable_weight w) (anti : Antitone v)
    (nonneg : ∀ a, 0 ≤ v a) (le : ∀ᶠ a in atTop, v a ≤ w a) :
    IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 le
  obtain ⟨R, hrR, h_base_le_r, hR⟩ : ∃ R, r ≤ R ∧ R₀ ≤ R ∧ 0 ≤ R := ⟨max r (max R₀ 0), by simp⟩
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  refine IntegrableOn.union (IntegrableOn.mono_set ?_ Ioc_subset_Icc_self) ?_
  · exact (anti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).continuousOn_mul
      continuousOn_id isCompact_Icc
  refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
    (measurable_id.mul anti.measurable).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  have ha0 : 0 ≤ a := hR.trans ha.le
  rw [Real.norm_of_nonneg (mul_nonneg ha0 (nonneg a))]
  exact mul_le_mul_of_nonneg_left (hR₀ a (h_base_le_r.trans ha.le)) ha0

variable {L : Type*} [valued_complete_lattice L]

theorem integrable_negation_equiv (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun a => a * v a) (s := Iio 0)
  rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp] at e
  simpa [Function.comp_def, neg_mul, IntegrableOn] using e.symm

theorem step_val_has (x : step_function_structure_entropy_decomposition_determinant L) : decays_at_infinity_with_integrable_weight fun a => val (x.step a) :=
  ⟨by simpa [x.bot, valued_complete_lattice.val_bot] using valued_complete_lattice.antitone_val_tendsto_iInf x.anti, 0, x.h_integrable_on⟩

theorem reflected_step_has (x : step_function_structure_entropy_decomposition_determinant L) : decays_at_infinity_with_integrable_weight fun a => lift_sum_formula L - val (x.step (-a)) := by
  have h := (valued_complete_lattice.monotone_val_tendsto_iSup fun a b h => x.anti (neg_le_neg h)).const_sub (lift_sum_formula L)
  rw [neg_surjective.iSup_comp x.step, x.top] at h
  exact ⟨by simpa [lift_sum_formula] using h, 0,
    (integrable_negation_equiv fun a => lift_sum_formula L - val (x.step a)).1 x.h_integrable_4⟩

def left_continuous_from_below (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem sandwich_implies {s : ℝ → L} (anti : Antitone s) (left : left_continuous_from_below s) {u w : ℝ → ℝ}
    (hu : decays_at_infinity_with_integrable_weight u) (hw : decays_at_infinity_with_integrable_weight w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a)
    (lo : ∀ᶠ a in atTop, lift_sum_formula L - val (s (-a)) ≤ w a) : step_function_props s := by
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (left a), ?_, ?_,
    hu.integrable_on_positive_ray (fun a b h => val_monotone_orthogonal_pair_lattice_steps_3 (anti h)) (fun a => val_nonneg_orthogonal_pair_lattice_steps_3 _) hi, ?_⟩
  · refine val_ge_diameter_eq_top (le_of_tendsto (f := fun a => lift_sum_formula L - w a)
      (by simpa using hw.lim.const_sub (lift_sum_formula L)) (lo.mono fun a h => ?_))
    linarith [val_monotone_orthogonal_pair_lattice_steps_3 (le_iSup s (-a))]
  · exact nonpositive_implies_bot (ge_of_tendsto hu.lim (hi.mono fun a h => (val_monotone_orthogonal_pair_lattice_steps_3 (iInf_le s a)).trans h))
  · exact (integrable_negation_equiv fun a => lift_sum_formula L - val (s a)).2
      (hw.integrable_on_positive_ray (fun a b h => sub_le_sub_left (val_monotone_orthogonal_pair_lattice_steps_3 (anti (neg_le_neg h))) _)
        (fun a => sub_nonneg.2 (val_le_diameter _)) lo)

theorem step_sandwich_implies {s : ℝ → L} (anti : Antitone s) (left : left_continuous_from_below s) (x y : step_function_structure_entropy_decomposition_determinant L) {k : ℝ}
    (hk : 0 < k) (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k))
    (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : step_function_props s :=
  sandwich_implies anti left ((step_val_has x).bounded_div_instance hk) ((reflected_step_has y).bounded_div_instance hk)
    (hi.mono fun _ h => val_monotone_orthogonal_pair_lattice_steps_3 h) (lo.mono fun _ h => sub_le_sub_left (val_monotone_orthogonal_pair_lattice_steps_3 h) _)

theorem extreme_sandwich_implies {s : ℝ → L} (anti : Antitone s) (left : left_continuous_from_below s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : step_function_props s :=
  sandwich_implies anti left decays_at_infinity_with_integrable_weight.integrable_zero_2 decays_at_infinity_with_integrable_weight.integrable_zero_2 (hi.mono fun _ h => by simp [h, valued_complete_lattice.val_bot])
    (lo.mono fun _ h => by simp [h, lift_sum_formula])

theorem left_limit_implies_left_continuous {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : left_continuous_from_below s := by
  intro a
  obtain ⟨b, hb, hb'⟩ := ((h a).and eventually_mem_nhdsWithin).exists
  exact (iInf₂_le b hb').trans hb

theorem eventually_le_iff_le_of_nhdsLT (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · exact eventually_mem_nhdsWithin.mono fun b hb => iff_of_true ((le_of_lt hb).trans h) h
  · exact Eventually.mono (Ioo_mem_nhdsLT h) fun b hb =>
      iff_of_false (not_le.2 hb.1) (not_le.2 h)

theorem le_G1 (x : step_function_structure_entropy_decomposition_determinant L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem step_is_directed_downward (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  fun i j => ⟨⟨max (i : ℝ) j, max_lt i.2 j.2⟩, x.anti (le_max_left _ _), x.anti (le_max_right _ _)⟩

theorem step_eq_iInf_Iio (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem step_composed_with_monotone_g_tendsto (x : step_function_structure_entropy_decomposition_determinant L) {g : ℝ → ℝ} (mono : Monotone g)
    (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    step_function_props fun a => x.step (g a) := by
  refine step_sandwich_implies (fun a b h => x.anti (mono h)) (fun a => le_G1 x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact (iInf₂_le c hc).trans (x.anti hbc)

end entropy_decomposition_determinant.decay_step_function
