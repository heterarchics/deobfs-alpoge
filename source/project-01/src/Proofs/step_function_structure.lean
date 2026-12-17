module

public import Proofs.step_function_copair_integral
public import Proofs.orthogonal_pair_projection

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
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem finite_range_implies_step_function (h : (range x.step).Finite) : step_function_structure_orthogonal_pair_lattice_steps x.step :=
  let ⟨_, hR⟩ := exists_bounded_radius h
  hR.iterative_join

theorem step_function_structure_orthogonal_pair_lattice_steps.exists_extend_R (h : step_function_structure_orthogonal_pair_lattice_steps s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem step_function_structure_orthogonal_pair_lattice_steps.sub_2 (h : step_function_structure_orthogonal_pair_lattice_steps s) (c : ℝ) : step_function_structure_orthogonal_pair_lattice_steps fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem step_function_structure_orthogonal_pair_lattice_steps.combine_x (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') : step_function_structure_orthogonal_pair_lattice_steps fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.exists_extend_R
  obtain ⟨R', -, ring_hom_vanishing_coefficient, -⟩ := h'.exists_extend_R
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), ring_hom_vanishing_coefficient _ (min_le_right _ _), inf_idem]

theorem step_function_structure_orthogonal_pair_lattice_steps.sup_2 (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') : step_function_structure_orthogonal_pair_lattice_steps fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.exists_extend_R
  obtain ⟨R', -, -, h_extension_4⟩ := h'.exists_extend_R
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), h_extension_4 _ (le_max_right _ _), sup_idem]

def tag_of (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then top_val L else 0

theorem step_function_structure_orthogonal_pair_lattice_steps.step_function_kernel_integrable (h : step_function_structure_orthogonal_pair_lattice_steps s) : Integrable (tag_of s) := by
  obtain ⟨R, hR, low, high⟩ := h.exists_extend_R
  have h₁ : Antitone fun a => val (s a) := fun a b e => valued_lattice.val_monotone_modular_lattice_metric_2 (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then top_val L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, valued_complete_lattice.weighted_sum_nonnegativity, le_rfl]
  have int : IntegrableOn (tag_of s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [tag_of, low a (not_le.1 h).le, ite_eq_left (by linarith), top_val, sub_self]
  · rw [tag_of, high a (not_le.1 h).le, ite_eq_right (by linarith), valued_complete_lattice.val_bot, sub_self]

theorem rel_as_kernel_difference_inf (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = tag_of s a - tag_of (fun a => s a ⊓ s' a) a := by
  rw [rel, tag_of, tag_of]; ring

theorem rel_as_kernel_difference_sup (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = tag_of (fun a => s a ⊔ s' a) a - tag_of s' a := by
  rw [rel_eq_val_join_sub_val_modular_lattice_metric_2, tag_of, tag_of]; ring

theorem step_function_structure_orthogonal_pair_lattice_steps.rel_of_step_functions_integrable (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [rel_as_kernel_difference_inf s s']
  exact h.step_function_kernel_integrable.sub (h.combine_x h').step_function_kernel_integrable

theorem step_function_structure_orthogonal_pair_lattice_steps.integral_rel_via_inf (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') :
    ∫ a, rel (s a) (s' a) = (∫ a, tag_of s a) - ∫ a, tag_of (fun a => s a ⊓ s' a) a := by
  simp only [rel_as_kernel_difference_inf s s']
  exact integral_sub h.step_function_kernel_integrable (h.combine_x h').step_function_kernel_integrable

theorem step_function_structure_orthogonal_pair_lattice_steps.integral_rel_via_sup (h : step_function_structure_orthogonal_pair_lattice_steps s) (h' : step_function_structure_orthogonal_pair_lattice_steps s') :
    ∫ a, rel (s a) (s' a) = (∫ a, tag_of (fun a => s a ⊔ s' a) a) - ∫ a, tag_of s' a := by
  simp only [rel_as_kernel_difference_sup s s']
  exact integral_sub (h.sup_2 h').step_function_kernel_integrable h'.step_function_kernel_integrable

theorem zero_at_zero_orthogonal_pair_lattice_steps : bounded_support_step (0 : step_function_structure_entropy_decomposition_determinant L) 0 :=
  ⟨fun a ha => const_step_eq_top_le (by simpa using ha), fun _ ha => const_step_eq_bot_gt ha⟩

theorem integral_step_zero_eq_zero : ∫ a, tag_of (0 : step_function_structure_entropy_decomposition_determinant L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [tag_of, zero_step_eq_ite, ite_eq_left h.le, ite_eq_left h, top_val, sub_self, Pi.zero_apply]
  · rw [tag_of, zero_step_eq_ite, ite_eq_right h.not_ge, ite_eq_right h.not_gt, valued_complete_lattice.val_bot, sub_self, Pi.zero_apply]

theorem step_function_structure_orthogonal_pair_lattice_steps.F_image_has_zero_mean (h : step_function_structure_orthogonal_pair_lattice_steps x.step) : x.step_mean = ∫ a, tag_of x.step a := by
  have h₀ : step_function_structure_orthogonal_pair_lattice_steps (0 : step_function_structure_entropy_decomposition_determinant L).step := zero_at_zero_orthogonal_pair_lattice_steps.iterative_join
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (joint_step_measure x 0) := (pair_fst_integrable x 0).sub (pair_snd_integrable x 0)
  have pos := integral_max_copair_equals_rel_integral x 0
  have neg := integral_max_copair_equals_rel_integral 0 x
  rw [pair_measure_swap x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.integral_rel_via_inf h,
    integral_step_zero_eq_zero] at neg
  rw [h.integral_rel_via_inf h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂joint_step_measure x 0 = x.step_mean := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (pair_fst_integrable x 0) (pair_snd_integrable x 0), ← x_mean_via_measure, ← y_mean_via_measure, mass_zero, sub_zero]
  have pair_snd_has_int_bound : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (joint_step_measure x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part pair_snd_has_int_bound, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : step_function_structure_entropy_decomposition_determinant L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem step_function_structure_orthogonal_pair_lattice_steps.integrable_on_positive_reals_of_pair_function (hx : step_function_structure_orthogonal_pair_lattice_steps x.step) (hy : step_function_structure_orthogonal_pair_lattice_steps y.step) : IntegrableOn (cross_rel x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.exists_extend_R
  obtain ⟨R', hR', ring_hom_vanishing_coefficient, h_extension_4⟩ := hy.exists_extend_R
  have relation_to_sigma_equivariant_maps_and_constructible_functions_2 : bounded_support_step x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have weight_value_nonzero_at : bounded_support_step y (R + R') := ⟨fun a ha => ring_hom_vanishing_coefficient a (by linarith), fun a ha => h_extension_4 a (by linarith)⟩
  have anti : Antitone (cross_rel x y) := fun r r' e =>
    integral_mono (hx.rel_of_step_functions_integrable (hy.sub_2 r')) (hx.rel_of_step_functions_integrable (hy.sub_2 r)) fun a =>
      rel_antimono_right _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * top_val L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (distance_nonneg_orthogonal_pair_lattice_steps x y r)]
  refine distance_bound_via_indicator relation_to_sigma_equivariant_maps_and_constructible_functions_2 weight_value_nonzero_at (fun a => ?_) hr
  rw [rel]
  linarith [valued_complete_lattice.val_le_top (x.step a), valued_complete_lattice.padic_val_nonneg_from_norm_bound (x.step a ⊓ y.step a)]

theorem finite_range_implies_locally_constant_orthogonal_pair_lattice_steps_2 (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => valued_lattice.val_monotone_modular_lattice_metric_2 (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact val_antisymm (x.anti h) e.ge
  · exact (val_antisymm (x.anti h) e.le).symm

theorem finite_range_step_dense_orthogonal_pair_lattice_steps_2 : Dense {y : step_function_structure_entropy_decomposition_determinant L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := finite_range_dense_approximation x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem translation_preserves_finite_range (hx : (range x.step).Finite) (c : ℝ) : (range (x.is_unit_translation c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem zero_step_finite_range_orthogonal_pair_lattice_steps_2 : (range (0 : step_function_structure_entropy_decomposition_determinant L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [zero_step_eq_ite]; split_ifs <;> simp)

theorem scalar_mult_preserves_finite_range (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]; exact zero_step_finite_range_orthogonal_pair_lattice_steps_2
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (smul_step_eq_step_div ht x a).symm⟩)

theorem translation_is_isometry (c : ℝ) : Isometry fun x : step_function_structure_entropy_decomposition_determinant L => x.is_unit_translation c :=
  Isometry.of_dist_eq fun x y => shift_preserves_distance_orthogonal_pair_lattice_steps x y c

theorem continuous_orthogonal_pair_lattice_steps_2 : Continuous (step_mean : step_function_structure_entropy_decomposition_determinant L → ℝ) := by
  have e : (step_mean : step_function_structure_entropy_decomposition_determinant L → ℝ) = fun x => inner_product_def (const 1) x := funext fun x => by rw [pairing_const_left, one_mul]
  rw [e]
  exact inner_continuous_normed_cone_structure_2.comp (Continuous.prodMk_right _)

theorem zero_eq_zero_orthogonal_pair_lattice_steps : (0 : step_function_structure_entropy_decomposition_determinant L).shift_by_neg_mean = 0 := by rw [shift_by_neg_mean, mass_zero, neg_zero, shift_zero_eq_id_orthogonal_pair_lattice_steps]

theorem smul_orthogonal_pair_lattice_steps (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : (t • x).shift_by_neg_mean = t • x.shift_by_neg_mean := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, zero_eq_zero_orthogonal_pair_lattice_steps]
  · ext a
    rw [shift_by_neg_mean, shift_by_neg_mean, shift_step_eq_translate, smul_step_eq_step_div ht, smul_step_eq_step_div ht, shift_step_eq_translate, mass_smul]
    congr 1
    field_simp

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
