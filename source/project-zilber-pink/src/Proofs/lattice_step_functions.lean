module

public import Proofs.step_function_integration_2
public import Proofs.projection_orth_decomp

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L] {s s' : ℝ → L} {x y : step_function_structure_entropy_decomposition_determinant L}

structure step_function_structure_orthogonal_pair_lattice_steps (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem bounded_support_step.iterative_join {R : ℝ} (h : bounded_support_step x R) : step_function_structure_orthogonal_pair_lattice_steps x.step :=
  ⟨x.anti, ⟨-R, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by linarith)⟩⟩

theorem finite_range_step_implies (h : (range x.step).Finite) : step_function_structure_orthogonal_pair_lattice_steps x.step :=
  (finite_range_step_has_bounded_variation h).choose_spec.iterative_join

theorem step_function_structure_orthogonal_pair_lattice_steps.extend_rank_function (h : step_function_structure_orthogonal_pair_lattice_steps s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  refine ⟨|a| + |b|, by positivity, fun c hc => top_unique ?_, fun c hc => bot_unique ?_⟩
  · exact ha.ge.trans (anti (by linarith [neg_abs_le a, abs_nonneg b]))
  · exact (anti (by linarith [le_abs_self b, abs_nonneg a])).trans hb.le

theorem step_function_structure_orthogonal_pair_lattice_steps.sub_2 (h : step_function_structure_orthogonal_pair_lattice_steps s) (c : ℝ) : step_function_structure_orthogonal_pair_lattice_steps fun a => s (a - c) := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  exact ⟨fun u v huv => anti (by linarith), ⟨a + c, by simpa using ha⟩, b + c, by simpa using hb⟩

private theorem step_function_structure_orthogonal_pair_lattice_steps.map₂ {f : L → L → L} (hf : ∀ {a b c d : L}, a ≤ b → c ≤ d → f a c ≤ f b d)
    (ht : f ⊤ ⊤ = ⊤) (hb : f ⊥ ⊥ = ⊥) (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') :
    step_function_structure_orthogonal_pair_lattice_steps fun a => f (s a) (s' a) := by
  obtain ⟨R, -, hl, hh⟩ := h.extend_rank_function
  obtain ⟨R', -, hl', hh'⟩ := h'.extend_rank_function
  refine ⟨fun a b hab => hf (h.anti hab) (h'.anti hab), ⟨-max R R', ?_⟩, max R R', ?_⟩
  · rw [hl _ (by simp), hl' _ (by simp), ht]
  · rw [hh _ (by simp), hh' _ (by simp), hb]

theorem step_function_structure_orthogonal_pair_lattice_steps.good_map_inter (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') : step_function_structure_orthogonal_pair_lattice_steps fun a => s a ⊓ s' a :=
  h.map₂ inf_le_inf (by simp) (by simp) h'

theorem step_function_structure_orthogonal_pair_lattice_steps.height_sup_le_bounded_arithmetic_instances_3 (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') : step_function_structure_orthogonal_pair_lattice_steps fun a => s a ⊔ s' a :=
  h.map₂ sup_le_sup (by simp) (by simp) h'

def tag_of (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then lift_sum_formula L else 0

private theorem zero_outside_support {R : ℝ} (hR : 0 ≤ R) (hl : ∀ a ≤ -R, s a = ⊤) (hh : ∀ a ≥ R, s a = ⊥)
    {a : ℝ} (ha : a ∉ Icc (-R) R) : tag_of s a = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · simp [tag_of, hl a ha.le, show a < 0 by linarith, lift_sum_formula]
  · simp [tag_of, hh a ha.le, valued_complete_lattice.val_bot, show ¬a < 0 by linarith]

private theorem antitone_val_preserved (h : Antitone s) : Antitone fun a => val (s a) :=
  fun _ _ hab => val_monotone_orthogonal_pair_lattice_steps_3 (h hab)

theorem step_function_structure_orthogonal_pair_lattice_steps.integrable_of_condition (h : step_function_structure_orthogonal_pair_lattice_steps s) : Integrable (tag_of s) := by
  obtain ⟨R, hR, hl, hh⟩ := h.extend_rank_function
  have hm : Measurable (tag_of s) :=
    (antitone_val_preserved h.anti).measurable.sub
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-R) R) ?_ fun a ha => ?_
  · refine Measure.integrableOn_of_bounded (M := 2 * lift_sum_formula L) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_le, tag_of]
    split_ifs <;> constructor <;> linarith [valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 (s a), valued_complete_lattice.val_le_diameter (s a)]
  · exact zero_outside_support hR hl hh ha

theorem rel_eq_diff_inf (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = tag_of s a - tag_of (fun a => s a ⊓ s' a) a := by
  simp [tag_of, rel]

theorem rel_eq_diff_sup (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = tag_of (fun a => s a ⊔ s' a) a - tag_of s' a := by
  simp [rel_eq_val_join_sub_val_modular_lattice_metric_3, tag_of]

theorem step_function_structure_orthogonal_pair_lattice_steps.integrable_rel_step (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') :
    Integrable fun a => rel (s a) (s' a) :=
  (h.integrable_of_condition.sub (h.good_map_inter h').integrable_of_condition).congr
    (ae_of_all _ fun a => (rel_eq_diff_inf s s' a).symm)

theorem step_function_structure_orthogonal_pair_lattice_steps.integral_rel_eq_diff_inf (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') :
    ∫ a, rel (s a) (s' a) = (∫ a, tag_of s a) - ∫ a, tag_of (fun a => s a ⊓ s' a) a := by
  simp_rw [rel_eq_diff_inf s s']
  exact integral_sub h.integrable_of_condition (h.good_map_inter h').integrable_of_condition

theorem step_function_structure_orthogonal_pair_lattice_steps.integral_rel_eq_diff_sup (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') :
    ∫ a, rel (s a) (s' a) = (∫ a, tag_of (fun a => s a ⊔ s' a) a) - ∫ a, tag_of s' a := by
  simp_rw [rel_eq_diff_sup s s']
  exact integral_sub (h.height_sup_le_bounded_arithmetic_instances_3 h').integrable_of_condition h'.integrable_of_condition

theorem zero_orthogonal_pair_lattice_steps : bounded_support_step (0 : step_function_structure_entropy_decomposition_determinant L) 0 :=
  ⟨fun a ha => by simp [zero_step_in_distinguished_subset, show a ≤ 0 by linarith],
    fun a ha => by simp [zero_step_in_distinguished_subset, not_le.2 ha]⟩

theorem step_function_structure_orthogonal_pair_lattice_steps.eq_integral_step (h : step_function_structure_orthogonal_pair_lattice_steps x.step) : x.step_mean = ∫ a, tag_of x.step a := by
  obtain ⟨R, hR, hl, hh⟩ := h.extend_rank_function
  have e := step_integral_formula_orthogonal_pair_lattice_steps_2 hR (hl _ le_rfl) (fun a ha => hh a ha.le) (lift_equiv ⊤)
  simp only [pairing_of_L_eq_inf_val, inf_top_eq, step_mean_eq_val] at e
  rw [hermitian_trace_form_symmetric, step_top_eq_const_one, pairing_const_left, one_mul] at e
  have hc : IntervalIntegrable (fun a : ℝ => if a < 0 then lift_sum_formula L else 0) volume (-R) R :=
    (show Antitone fun a : ℝ => if a < 0 then lift_sum_formula L else 0 from fun a b hab => by
      dsimp only
      split_ifs <;> linarith [valued_complete_lattice.weighted_sum_nonnegativity (L := L)]).intervalIntegrable
  have hi : ∫ a in (-R)..R, (if a < 0 then lift_sum_formula L else 0) = R * lift_sum_formula L := by
    rw [intervalIntegral.integral_of_le (by linarith),
      show (fun a : ℝ => if a < 0 then lift_sum_formula L else 0) = (Iio 0).indicator fun _ => lift_sum_formula L from rfl,
      integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, setIntegral_const,
      show Iio 0 ∩ Ioc (-R) R = Ioo (-R) 0 by ext; simp; grind]
    simp [hR]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => zero_outside_support hR hl hh ha,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), e]
  unfold tag_of
  rw [intervalIntegral.integral_sub (antitone_val_preserved x.anti).intervalIntegrable hc, hi, lift_sum_formula]
  ring

theorem integral_zero_step_eq_zero : ∫ a, tag_of (0 : step_function_structure_entropy_decomposition_determinant L).step a = 0 := by
  rw [← zero_orthogonal_pair_lattice_steps.iterative_join.eq_integral_step, F_map_mean_zero]

theorem step_function_structure_orthogonal_pair_lattice_steps.integrable_on (hx : step_function_structure_orthogonal_pair_lattice_steps x.step) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step) :
    IntegrableOn (cross_rel x y) (Ioi 0) := by
  obtain ⟨R, -, -, hh⟩ := hx.extend_rank_function
  obtain ⟨R', -, hl', -⟩ := hy.extend_rank_function
  have hint : ∀ r, Integrable fun a => rel (x.step a) (y.step (a - r)) :=
    fun r => hx.integrable_rel_step (hy.sub_2 r)
  have anti : Antitone (cross_rel x y) := fun r r' hr => by
    unfold cross_rel
    exact integral_mono (hint r') (hint r) fun a => rel_antitone_right_submodule_relation_properties _ (hy.anti (by linarith))
  have zero : ∀ r ∈ Ioi (R + R'), cross_rel x y r = 0 := fun r hr =>
    integral_eq_zero_of_ae (ae_of_all _ fun a => by
      by_cases ha : R ≤ a
      · simp [hh a ha, rel]
      · simp [hl' (a - r) (by linarith [mem_Ioi.1 hr]), rel])
  refine (((anti.antitoneOn (Icc 0 (R + R'))).integrableOn_isCompact isCompact_Icc).union
    (integrableOn_zero.congr_fun (fun r hr => (zero r hr).symm) measurableSet_Ioi)).mono_set
    fun r (hr : 0 < r) => (le_or_gt r (R + R')).imp (⟨hr.le, ·⟩) id

theorem finite_range_implies_locally_constant_orthogonal_pair_lattice_steps_3 (hx : (range x.step).Finite) :
    ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  obtain ⟨n, β, -, -, hβ⟩ := finite_step_strictly_monic_decomposition hx
  filter_upwards [(finite_range β).countable.ae_notMem volume] with a ha
  have : ∀ᶠ b in 𝓝 a, ∀ i, (b ≤ β i ↔ a ≤ β i) := by
    refine eventually_all.2 fun i => ?_
    rcases lt_or_gt_of_ne (fun e => ha ⟨i, e.symm⟩ : a ≠ β i) with h | h
    · filter_upwards [Iio_mem_nhds h] with b hb
      exact iff_of_true hb.le h.le
    · filter_upwards [Ioi_mem_nhds h] with b hb
      exact iff_of_false (not_le.2 hb) (not_le.2 h)
  filter_upwards [this] with b hb
  rw [hβ b, hβ a]
  exact iSup_congr fun i => iSup_congr_Prop (hb i) fun _ => rfl

theorem finite_range_step_dense_orthogonal_pair_lattice_steps_3 : Dense {y : step_function_structure_entropy_decomposition_determinant L | (range y.step).Finite} :=
  finite_step_dense

theorem step_range_finite_of_scaled (hx : (range x.step).Finite) (c : ℝ) : (range (x.translate_step c).step).Finite :=
  hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - c, (shift_step_eq_translate x c a).symm⟩)

theorem zero_step_finite_range_orthogonal_pair_lattice_steps_3 : (range (0 : step_function_structure_entropy_decomposition_determinant L).step).Finite :=
  (toFinite ({⊤, ⊥} : Set L)).subset (by rintro _ ⟨a, rfl⟩; rw [zero_step_in_distinguished_subset]; split_ifs <;> simp)

theorem finite_range_preserved_under_smul (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul' x]
    exact zero_step_finite_range_orthogonal_pair_lattice_steps_3
  · exact hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a / t, (smul_step_eq_apply ht x a).symm⟩)

theorem translation_is_isometry (c : ℝ) : Isometry fun x : step_function_structure_entropy_decomposition_determinant L => x.translate_step c :=
  Isometry.of_dist_eq fun x y => dist_preserved_under_step_map x y c

theorem norm_on_step_function_is_continuous : Continuous (step_mean : step_function_structure_entropy_decomposition_determinant L → ℝ) :=
  (continuous_inner_product_identities_2.comp ((continuous_const (y := (const 1 : step_function_structure_entropy_decomposition_determinant L))).prodMk continuous_id)).congr
    fun x => by simp [pairing_const_left]

theorem norm_zero_orthogonal_pair_lattice_steps : (0 : step_function_structure_entropy_decomposition_determinant L).is_rat_of = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, F_map_mean_zero, neg_zero, step_zero_eq_self]

theorem norm_smul_orthogonal_pair_lattice_steps (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : (t • x).is_rat_of = t • x.is_rat_of := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul', normed_smul_metric_space.zero_smul', norm_zero_orthogonal_pair_lattice_steps]
  · ext a
    simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of, shift_step_eq_translate, rho_uniform_decomposition, smul_step_eq_apply ht]
    congr 1
    field_simp

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
