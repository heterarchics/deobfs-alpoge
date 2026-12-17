module

public import Proofs.valuation_lattice_optimality
public import Proofs.distance_zero_relation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

variable {x x' : step_function_structure_entropy_decomposition_determinant L}

theorem relation_iff_sum_zero_ae : is_orthogonal_pair x x' ↔ ∀ᵐ p ∂joint_step_measure x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : step_function_structure_entropy_decomposition_determinant L).ad_equiv_t_scalar_action, a ∈ Icc (-0 : ℝ) 0 :=
      support_in_interval_ae (const_step_eq_top_le (by simp)) fun a ha => const_step_eq_bot_gt ha
    rw [← h, sup_convolution_vdistribution_formula] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine norm_eq_zero_iff_normed_cone_structure.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [second_moment_eq_integral_sq, sup_convolution_vdistribution_formula, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem coupling_equals_map_to_diagonal (h : is_orthogonal_pair x x') : joint_step_measure x x' = x.ad_equiv_t_scalar_action.map fun a => (a, -a) := by
  rw [← coupling_fst_map_eq x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [relation_iff_sum_zero_ae.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem dual_step_map_neg (h : is_orthogonal_pair x x') : x'.ad_equiv_t_scalar_action = x.ad_equiv_t_scalar_action.map Neg.neg := by
  rw [← coupling_snd_map_eq x x', coupling_equals_map_to_diagonal h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem dual_value_negation (h : is_orthogonal_pair x x') : x'.step_mean = -x.step_mean := by
  rw [step_mean, dual_step_map_neg h, integral_map (by fun_prop) (by fun_prop), integral_neg, step_mean]

theorem dual_step_inf_val (h : is_orthogonal_pair x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.ad_equiv_t_scalar_action.real (Icc a b) := by
  rw [← pair_measure_quadrant_formula, coupling_equals_map_to_diagonal h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem dual_step_sum_bound (h : is_orthogonal_pair x x') (a : ℝ) : top_val L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.ad_equiv_t_scalar_action.real (Iic a) := by
    rw [← real_icI_eq_val_step, dual_step_map_neg h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.ad_equiv_t_scalar_action) (Iio_subset_Iic_self (a := a))
  rw [real_iio_eq_total_minus_step] at this
  linarith

theorem dual_step_disjoint_zero_measure (h : is_orthogonal_pair x x') {a b : ℝ} (hab : x.ad_equiv_t_scalar_action (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  valued_complete_lattice.val_nonpos_eq_bot (by rw [dual_step_inf_val h, Measure.real, hab, ENNReal.toReal_zero])

private theorem val_sup_of_disjoint {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← valued_lattice.val_add_lattice, h, valued_complete_lattice.val_bot, add_zero]

theorem dual_step_complement_point (h : is_orthogonal_pair x x') {a : ℝ} (ha : x.ad_equiv_t_scalar_action {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have and_subspace_intersection_trivial := dual_step_disjoint_zero_measure h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq and_subspace_intersection_trivial (valued_complete_lattice.val_ge_diameter_eq_top (by rw [val_sup_of_disjoint and_subspace_intersection_trivial]; exact dual_step_sum_bound h a))

theorem dual_step_complement_sup (h : is_orthogonal_pair x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have and_subspace_intersection_trivial : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    dual_step_disjoint_zero_measure h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (valued_complete_lattice.val_ge_diameter_eq_top ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', valued_complete_lattice.inf_iSup_distrib dir]
    exact iSup_eq_bot.2 fun b => by simpa using and_subspace_intersection_trivial (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine le_of_tendsto_left (f := fun _ => top_val L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((step_val_left_continuous_orthogonal_pair_lattice_steps_2 x a).const_add _)
    have h₁ := val_sup_of_disjoint (and_subspace_intersection_trivial c hc)
    have h₂ := val_monotone_modular_lattice_metric_2 (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [dual_step_sum_bound h c]

private theorem compl_step_ae_condition {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂joint_step_measure x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (joint_step_measure x x').real (Ici a ×ˢ Ici b) = 0 := by rw [pair_measure_quadrant_formula, h.inf_eq_bot, valued_complete_lattice.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (joint_step_measure x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := joint_step_measure x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, pair_measure_half_line, coupling_real_univ_prod_icI_eq_val_step,
      ← val_sup_of_disjoint h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, coupling_real_univ_eq_total, top_val, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem dual_of_dense_complement {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : is_orthogonal_pair x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine relation_iff_sum_zero_ae.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => compl_step_ae_condition (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem dual_preserved_under_comp (h : is_orthogonal_pair x x') (φ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hφ' : chain_threshold_structure fun a => -φ (-a)) :
    is_orthogonal_pair (comp φ hφ x) (comp _ hφ' x') := by
  have image_measurable_set : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [relation_iff_sum_zero_ae, pair_map_composition, ae_map_iff image_measurable_set.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [relation_iff_sum_zero_ae.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem no_point_mass (x : step_function_structure_entropy_decomposition_determinant L) : ∀ᵐ a, x.ad_equiv_t_scalar_action {a} = 0 := by
  have count : {a | 0 < x.ad_equiv_t_scalar_action {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
