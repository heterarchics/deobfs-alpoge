module

public import Proofs.step_function_cross_distance

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.decay_step_function
open valued_lattice valued_complete_lattice

structure decays_at_infinity_with_integrable_weight (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem decays_at_infinity_with_integrable_weight.zero_2 : decays_at_infinity_with_integrable_weight fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem decays_at_infinity_with_integrable_weight.add {u w : ℝ → ℝ} (hu : decays_at_infinity_with_integrable_weight u) (hw : decays_at_infinity_with_integrable_weight w) : decays_at_infinity_with_integrable_weight fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))

theorem decays_at_infinity_with_integrable_weight.has_integral_value_smul {w : ℝ → ℝ} (hw : decays_at_infinity_with_integrable_weight w) (C : ℝ) : decays_at_infinity_with_integrable_weight fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C

theorem decays_at_infinity_with_integrable_weight.property_closed_under_division {w : ℝ → ℝ} (hw : decays_at_infinity_with_integrable_weight w) {k : ℝ} (hk : 0 < k) : decays_at_infinity_with_integrable_weight fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a * w a) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp

theorem decays_at_infinity_with_integrable_weight.decay_condition_comparison_integrability {v w : ℝ → ℝ} (hw : decays_at_infinity_with_integrable_weight w) (anti : Antitone v) (nonneg : ∀ a, 0 ≤ v a)
    (le : ∀ᶠ a in atTop, v a ≤ w a) : IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR : 0 ≤ R := le_max_left _ _
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have log_bound_7 : t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have of_target : IntegrableOn (fun a => a * v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have tail_span : IntegrableOn (fun a => a * v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀ : 0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (log_bound_7.trans (le_of_lt ha))) ha₀
  refine (of_target.union tail_span).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h

variable {L : Type*} [valued_complete_lattice L]

theorem integrable_negation_reflection (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg

theorem step_function_val_decays_at_infinity (x : step_function_structure_entropy_decomposition_determinant L) : decays_at_infinity_with_integrable_weight fun a => val (x.step a) := by
  refine ⟨?_, 0, x.h_integrable_on⟩
  have := val_antitone_tendsto_iInf x.anti
  rwa [x.bot, val_bot] at this

theorem reflected_step_val_decays_at_infinity (x : step_function_structure_entropy_decomposition_determinant L) : decays_at_infinity_with_integrable_weight fun a => top_val L - val (x.step (-a)) := by
  refine ⟨?_, 0, (integrable_negation_reflection _).1 x.h_integrable_3⟩
  have mono : Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top : ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (val_monotone_tendsto_iSup mono).const_sub (top_val L)
  rwa [top, top_val, sub_self] at this

def left_continuous_from_below (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem antitone_convergence_via_upper_lower_bounds {s : ℝ → L} (anti : Antitone s) (left : left_continuous_from_below s) {u w : ℝ → ℝ} (hu : decays_at_infinity_with_integrable_weight u)
    (hw : decays_at_infinity_with_integrable_weight w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a) (lo : ∀ᶠ a in atTop, top_val L - val (s (-a)) ≤ w a) :
    step_function_props s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine val_ge_diameter_eq_top (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (val_monotone_modular_lattice_metric_2 (le_iSup s (-a))) _
  bot := val_nonpos_eq_bot (ge_of_tendsto hu.lim (hi.mono fun a ha => (val_monotone_modular_lattice_metric_2 (iInf_le s a)).trans ha))
  h_integrable_on := hu.decay_condition_comparison_integrability (fun _ _ h => val_monotone_modular_lattice_metric_2 (anti h)) (fun _ => padic_val_nonneg_from_norm_bound _) hi
  h_integrable_3 := (integrable_negation_reflection fun a => top_val L - val (s a)).2 <|
    hw.decay_condition_comparison_integrability (fun _ _ h => sub_le_sub_left (val_monotone_modular_lattice_metric_2 (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (val_le_top _)) lo

theorem antitone_convergence_via_step_bounds {s : ℝ → L} (anti : Antitone s) (left : left_continuous_from_below s) (x y : step_function_structure_entropy_decomposition_determinant L) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k)) (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : step_function_props s :=
  antitone_convergence_via_upper_lower_bounds anti left ((step_function_val_decays_at_infinity x).property_closed_under_division hk) ((reflected_step_val_decays_at_infinity y).property_closed_under_division hk) (hi.mono fun _ h => val_monotone_modular_lattice_metric_2 h)
    (lo.mono fun _ h => sub_le_sub_left (val_monotone_modular_lattice_metric_2 h) _)

theorem antitone_convergence_via_top_bottom {s : ℝ → L} (anti : Antitone s) (left : left_continuous_from_below s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : step_function_props s :=
  antitone_convergence_via_upper_lower_bounds anti left .zero_2 .zero_2 (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, top_val, sub_self])

theorem left_continuous_implies_left_limit_property {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : left_continuous_from_below s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb

theorem eventually_le_in_left_nhds_iff (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge

theorem step_right_continuous (x : step_function_structure_entropy_decomposition_determinant L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem step_directed_on_Iio (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h

theorem step_eq_iInf_Iio (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem step_composition_convergence (x : step_function_structure_entropy_decomposition_determinant L) {g : ℝ → ℝ} (mono : Monotone g) (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k : ℝ} (hk : 0 < k) (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    step_function_props fun a => x.step (g a) := by
  refine antitone_convergence_via_step_bounds (x.anti.comp_monotone mono) (fun a => step_right_continuous x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)

end entropy_decomposition_determinant.decay_step_function
