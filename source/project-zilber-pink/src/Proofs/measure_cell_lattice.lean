module

public import Proofs.lattice_eval_orthogonal
import Proofs.isometry_inner_product
import Proofs.measurable_filtration_top
import Proofs.step_function_convolution_3
import Proofs.call_option_integrability

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure measure_cell_structure (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [valued_complete_lattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  cell_univ_eq_top : cell Set.univ = ⊤
  cell_inter_inf : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  cell_additive : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  cell_measure_eq : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] measure_cell_structure.fin
namespace measure_cell_structure
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [valued_complete_lattice L] (C : measure_cell_structure Ω L)
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
private theorem val_antisymm_eq {a b : L} (h : a ≤ b) (boolean_component_weight : val b ≤ val a) : a = b :=
  (lt_or_eq_of_le h).resolve_left fun hl => absurd boolean_component_weight (not_le.2 (valued_lattice.strict hl))

theorem cell_empty_is_bot : C.cell ∅ = ⊥ :=
  (val_antisymm_eq bot_le (by rw [C.cell_measure_eq _ .empty, measureReal_empty, valued_complete_lattice.val_bot])).symm

private theorem cell_monotone_subset_cell_fiber_decomposition_3 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : C.cell E ≤ C.cell F :=
  inf_eq_left.1 (by rw [← C.cell_inter_inf E F hE hF, Set.inter_eq_left.2 h])

theorem cell_monotone_ae_subset {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  rw [← inf_eq_left, ← C.cell_inter_inf E F hE hF]
  exact val_antisymm_eq (C.cell_monotone_subset_cell_fiber_decomposition_3 (hE.inter hF) hE Set.inter_subset_left) (by
    rw [C.cell_measure_eq _ hE, C.cell_measure_eq _ (hE.inter hF)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (h.mono fun _ h1 h2 => ⟨h2, h1 h2⟩)))

private theorem cell_ae_eq {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E =ᵐ[C.ν] F) : C.cell E = C.cell F :=
  le_antisymm (C.cell_monotone_ae_subset hE hF h.le) (C.cell_monotone_ae_subset hF hE h.symm.le)

private theorem val_eq_M_val : lift_sum_formula L = C.ν.real Set.univ := by
  rw [lift_sum_formula, ← C.cell_univ_eq_top, C.cell_measure_eq _ MeasurableSet.univ]

private theorem cell_disjoint_cell_decomposable_measure_3 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.cell_inter_inf E F hE hF, Set.disjoint_iff_inter_eq_empty.1 h, C.cell_empty_is_bot]

theorem cell_complement_is_compl {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.cell_disjoint_cell_decomposable_measure_3 hE hE.compl disjoint_compl_right, codisjoint_iff.2 (by
    rw [← C.cell_additive _ _ hE hE.compl, Set.union_compl_self, C.cell_univ_eq_top])⟩

private theorem measurable_set_accumulate {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (k : ℕ) : MeasurableSet (Set.accumulate E k) :=
  .biUnion (Set.to_countable _) fun i _ => hE i

theorem cell_union_eq_iSup {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have hU := MeasurableSet.iUnion hE
  have step : ∀ k, C.cell (Set.accumulate E k) ≤ ⨆ n, C.cell (E n) := by
    intro k
    induction k with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ k ih =>
      rw [Set.accumulate_succ, C.cell_additive _ _ (measurable_set_accumulate hE k) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (val_antisymm_eq (iSup_le fun n => C.cell_monotone_subset_cell_fiber_decomposition_3 (hE n) hU (Set.subset_iUnion E n)) ?_).symm
  rw [C.cell_measure_eq _ hU]
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iUnion_accumulate (μ := C.ν) (s := E))
  exact le_of_tendsto' t fun k => (C.cell_measure_eq _ (measurable_set_accumulate hE k)).symm.trans_le
    (valued_lattice.strict.monotone (step k))

theorem cell_inter_eq_iInf {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have hI := MeasurableSet.iInter hE
  have hD : ∀ k, MeasurableSet (Set.dissipate E k) := fun k =>
    .biInter (Set.to_countable _) fun i _ => hE i
  have step : ∀ k, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E k) := by
    intro k
    induction k with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le _ 0
    | succ k ih =>
      rw [Set.dissipate_succ, C.cell_inter_inf _ _ (hD k) (hE _)]
      exact le_inf ih (iInf_le _ _)
  refine val_antisymm_eq (le_iInf fun n => C.cell_monotone_subset_cell_fiber_decomposition_3 hI (hE n) (Set.iInter_subset E n)) ?_
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iInter_atTop (μ := C.ν) (fun k => (hD k).nullMeasurableSet)
      Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)
  rw [Set.iInter_dissipate] at t
  rw [C.cell_measure_eq _ hI]
  exact ge_of_tendsto' t fun k => (valued_lattice.strict.monotone (step k)).trans_eq (C.cell_measure_eq _ (hD k))

private theorem threshold_time {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} :=
  measurableSet_le measurable_const hg

private theorem integrable_tail_moment {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IntegrableOn (fun a => a * C.ν.real {ω | a ≤ g ω}) (Set.Ioi 0) := by
  have hmeas : Measurable fun a : ℝ => a * C.ν.real {ω | a ≤ g ω} :=
    measurable_id.mul (Antitone.measurable fun a b hab =>
      measureReal_mono (fun ω hω => le_trans hab hω))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul C.ν (f := fun ω => max (g ω) 0)
    (Filter.Eventually.of_forall fun ω => le_max_right _ _) (hg.max measurable_const).aemeasurable
    two_pos
  have fin : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0 ^ (2 : ℝ)) ∂C.ν < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) h.integrable_sq.hasFiniteIntegral
    rw [Real.rpow_two, Real.enorm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      rcases le_total (g ω) 0 with hω | hω <;> simp [hω, sq_nonneg])
  rw [lc] at fin
  have e : ∫⁻ t in Set.Ioi 0, C.ν {a | t ≤ max (g a) 0} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
      ∫⁻ t in Set.Ioi 0, C.ν {ω | t ≤ g ω} * ENNReal.ofReal t := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    norm_num [le_max_iff, not_le.2 (Set.mem_Ioi.1 ht)]
  have extract_solution_from_related_config := ENNReal.lt_top_of_mul_ne_top_right fin.ne (ENNReal.ofReal_pos.2 two_pos).ne'
  rw [e] at extract_solution_from_related_config
  refine (le_of_eq ?_).trans_lt extract_solution_from_related_config
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 ≤ t := (Set.mem_Ioi.1 ht).le
  rw [Real.enorm_of_nonneg (mul_nonneg ht' measureReal_nonneg), ENNReal.ofReal_mul ht',
    ofReal_measureReal (measure_ne_top _ _), mul_comm]

private theorem strongly_measurable_cell_indicator {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    step_function_props fun a => C.cell {ω | a ≤ g ω} := by
  have lv := threshold_time hg
  refine ⟨fun a b hab => C.cell_monotone_subset_cell_fiber_decomposition_3 (lv b) (lv a) fun ω hω => le_trans hab hω, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a
    refine le_antisymm
      (le_iInf₂ fun b hb => C.cell_monotone_subset_cell_fiber_decomposition_3 (lv a) (lv b) fun ω hω => le_trans (le_of_lt hb) hω) ?_
    have e : {ω | a ≤ g ω} = ⋂ n : ℕ, {ω | a - 1 / ((n : ℝ) + 1) ≤ g ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => (sub_le_self _ Nat.one_div_pos_of_nat.le).trans h, le_of_tendsto' (by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat)⟩
    rw [e, C.cell_inter_eq_iInf fun n => lv _]
    exact le_iInf fun n => iInf₂_le _
      (by simp only [Set.mem_Iio]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  · refine top_unique ?_
    rw [← C.cell_univ_eq_top,
      ← (Set.iUnion_eq_univ_iff (f := fun n : ℕ => {ω | -(n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_ge (-g ω)).imp fun _ hn => neg_le.1 hn, C.cell_union_eq_iSup fun n => lv _]
    exact iSup_le fun n => le_iSup (fun a => C.cell {ω | a ≤ g ω}) _
  · refine bot_unique ?_
    rw [← C.cell_empty_is_bot,
      ← (Set.iInter_eq_empty_iff (f := fun n : ℕ => {ω | (n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_gt (g ω)).imp fun _ hn => not_le.2 hn, C.cell_inter_eq_iInf fun n => lv _]
    exact le_iInf fun n => iInf_le (fun a => C.cell {ω | a ≤ g ω}) _
  · exact (C.integrable_tail_moment hg h).congr_fun (fun a _ => by rw [C.cell_measure_eq _ (lv a)])
      measurableSet_Ioi
  · have hG := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2
        (C.integrable_tail_moment (g := fun ω => -g ω) hg.neg h.neg)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at hG
    have boolean_component_weight : Antitone fun a => val (C.cell {ω | a ≤ g ω}) := fun a b hab =>
      valued_lattice.strict.monotone (C.cell_monotone_subset_cell_fiber_decomposition_3 (lv b) (lv a) fun ω hω => le_trans hab hω)
    refine Integrable.mono hG
      (measurable_id.mul (measurable_const.sub boolean_component_weight.measurable)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2 (Filter.Eventually.of_forall fun a _ => ?_))
    have e : lift_sum_formula L - val (C.cell {ω | a ≤ g ω}) = C.ν.real {ω | a ≤ g ω}ᶜ := by
      rw [C.val_eq_M_val, C.cell_measure_eq _ (lv a), measureReal_compl (lv a)]
    simp only [Function.comp_apply, e, norm_mul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : ¬ a ≤ g ω) =>
      show -a ≤ -g ω from neg_le_neg (not_le.1 hω).le) (abs_nonneg a)

theorem compose_step_condition (f : Lp ℝ 2 C.ν) :
    step_function_props fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.strongly_measurable_cell_indicator (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)

def tag_of (f : Lp ℝ 2 C.ν) : step_function_structure_entropy_decomposition_determinant L :=
  step_function_structure_entropy_decomposition_determinant.of_exists_and_bound (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.compose_step_condition f)

theorem step_function_eq_cell_ae (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.tag_of f).step a = C.cell {ω | a ≤ g ω} :=
  C.cell_ae_eq (threshold_time (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable a) (threshold_time hg a)
    (((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans h).mono fun _ hω => congrArg (a ≤ ·) hω)

private theorem tov_nonempty (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable f).ae_eq_mk⟩

theorem pair_map_eq_pushforward (f g : Lp ℝ 2 C.ν) : joint_step_measure (C.tag_of f) (C.tag_of g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf', eval_shifted⟩ := C.tov_nonempty f
  obtain ⟨g', hg', eg⟩ := C.tov_nonempty g
  rw [Measure.map_congr (eval_shifted.prodMk eg)]
  refine joint_measure_uniqueness _ _ fun a b => ?_
  rw [map_measureReal_apply (hf'.prodMk hg') (measurableSet_Ici.prod measurableSet_Ici),
    C.step_function_eq_cell_ae f hf' eval_shifted, C.step_function_eq_cell_ae g hg' eg, ← C.cell_inter_inf _ _ (threshold_time hf' a) (threshold_time hg' b),
    C.cell_measure_eq _ ((threshold_time hf' a).inter (threshold_time hg' b))]
  rfl

theorem marginal_eq_pushforward (f : Lp ℝ 2 C.ν) : (C.tag_of f).measure_m_equals_opaque_constant = C.ν.map f := by
  obtain ⟨f', hf', eval_shifted⟩ := C.tov_nonempty f
  rw [Measure.map_congr eval_shifted]
  refine marginal_measure_uniqueness _ fun a => ?_
  rw [map_measureReal_apply hf' measurableSet_Ici, C.step_function_eq_cell_ae f hf' eval_shifted, C.cell_measure_eq _ (threshold_time hf' a)]
  rfl

theorem lp_to_step_isometry : Isometry C.tag_of := by
  refine Isometry.of_dist_eq fun f g => ?_
  obtain ⟨f', hf', eval_shifted⟩ := C.tov_nonempty f
  obtain ⟨g', hg', eg⟩ := C.tov_nonempty g
  have h1 : dist (C.tag_of f) (C.tag_of g) ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [integral_distance_squared_formula, pair_map_eq_pushforward, Measure.map_congr (eval_shifted.prodMk eg),
      integral_map (hf'.prodMk hg').aemeasurable
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).aestronglyMeasurable]
  have h2 : dist f g ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g, eval_shifted, eg] with ω h hf hg
    rw [h, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)

theorem lp_to_step_zero : C.tag_of 0 = 0 := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [C.step_function_eq_cell_ae 0 (measurable_zero) (Lp.coeFn_zero ℝ 2 C.ν) a, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs with h <;> simp [h, C.cell_univ_eq_top, C.cell_empty_is_bot]

private theorem lp_to_step_additive_and_inner (f g : Lp ℝ 2 C.ν) : C.tag_of (f + g) = C.tag_of f ⊞₂ C.tag_of g ∧
    fin_sum_inclusion (C.tag_of f) (C.tag_of g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.tag_of ((a : ℝ) • f) = a • C.tag_of f :=
  normed_smul_metric_space.isometry_preserves_inner_product (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.lp_to_step_isometry.dist_eq v w) C.lp_to_step_zero trivial trivial

theorem lp_to_step_additive (f g : Lp ℝ 2 C.ν) : C.tag_of (f + g) = C.tag_of f ⊞₂ C.tag_of g := (C.lp_to_step_additive_and_inner f g).1

theorem embedding_preserves_scalar_mult (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.tag_of ((c : ℝ) • f) = c • C.tag_of f :=
  (C.lp_to_step_additive_and_inner f f).2.2 c

theorem embedding_preserves_inner_product (f g : Lp ℝ 2 C.ν) : fin_sum_inclusion (C.tag_of f) (C.tag_of g) = inner ℝ f g := (C.lp_to_step_additive_and_inner f g).2.1

theorem embedding_negation_positive (f : Lp ℝ 2 C.ν) : is_orthogonal_pair (C.tag_of f) (C.tag_of (-f)) := by
  change C.tag_of f ⊞₂ C.tag_of (-f) = 0
  rw [← C.lp_to_step_additive, add_neg_cancel, C.lp_to_step_zero]

def is_orthogonal_at_level (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cell_is_positive {E : Set Ω} (hE : MeasurableSet E) : C.is_orthogonal_at_level (C.cell E) := fun F hF => by
  rw [← C.cell_inter_inf _ _ hE hF, ← C.cell_inter_inf _ _ hE hF.compl,
    ← C.cell_additive _ _ (hE.inter hF) (hE.inter hF.compl), Set.inter_union_compl]

private theorem cell_additivity_disjoint {S : L} (h : C.is_orthogonal_at_level S) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hd : Disjoint E F) :
    val (S ⊓ C.cell (E ∪ F)) = val (S ⊓ C.cell E) + val (S ⊓ C.cell F) := by
  have hU := hE.union hF
  have lift_upper_half_plane : Eᶜ ∩ (E ∪ F) = F := by
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union,
      Set.inter_eq_right.2 hd.subset_compl_left]
  have e1 : S ⊓ C.cell (E ∪ F) = S ⊓ C.cell E ⊔ S ⊓ C.cell F := by
    conv_lhs => rw [h E hE]
    rw [sup_inf_assoc_of_le _ (inf_le_right.trans (C.cell_monotone_subset_cell_fiber_decomposition_3 hE hU Set.subset_union_left)),
      inf_assoc,
      ← C.cell_inter_inf _ _ hE.compl hU, lift_upper_half_plane]
  have m := valued_lattice.val_add_modular (S ⊓ C.cell E) (S ⊓ C.cell F)
  have hb : S ⊓ C.cell E ⊓ (S ⊓ C.cell F) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans
      (disjoint_iff.1 (C.cell_disjoint_cell_decomposable_measure_3 hE hF hd)).le)
  rw [hb, valued_complete_lattice.val_bot] at m
  rw [e1]
  linarith

private theorem real_le_of_real_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {μ' : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {E : Set α} {F : Set β}
    (h : μ.real E ≤ μ'.real F) : μ E ≤ μ' F :=
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h

private theorem exists_measure_from_positive {S : L} (h : C.is_orthogonal_at_level S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  obtain ⟨μ, hfin, hμ⟩ := exists_measure_from_set_function C.ν (fun E => val (S ⊓ C.cell E))
    (fun I _ => val_nonneg_orthogonal_pair_lattice_steps_3 _)
    (fun I hI => by rw [← C.cell_measure_eq _ hI]; exact valued_lattice.strict.monotone inf_le_right)
    (fun E F hE hF hd => C.cell_additivity_disjoint h hE hF hd)
  refine ⟨μ, Measure.le_iff.2 fun E hE => real_le_of_real_le ?_, hμ⟩
  rw [hμ E hE, ← C.cell_measure_eq _ hE]
  exact valued_lattice.strict.monotone inf_le_right

theorem equality_characterization (S : L) : C.is_orthogonal_at_level S ↔ ∀ f, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (C.tag_of f) (C.tag_of (-f)) S := by
  constructor
  · intro h f
    obtain ⟨f', hf', eval_shifted⟩ := C.tov_nonempty f
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -f' ω :=
      (Lp.coeFn_neg f).trans (eval_shifted.mono fun ω hω => by simp [hω])
    refine ((C.embedding_negation_positive f).equality_characterization S).2 fun a ha => ?_
    have hE := threshold_time hf' a
    have h0 : C.ν (f' ⁻¹' {a}) = 0 := by
      rwa [C.marginal_eq_pushforward, Measure.map_congr eval_shifted, Measure.map_apply hf' (measurableSet_singleton a)] at ha
    have e : C.cell {ω | -a ≤ -f' ω} = C.cell {ω | a ≤ f' ω}ᶜ :=
      C.cell_ae_eq (threshold_time hf'.neg _) hE.compl ((measure_eq_zero_iff_ae_notMem.1 h0).mono
        fun ω hω => propext (by simp at hω ⊢; grind))
    rw [C.step_function_eq_cell_ae f hf' eval_shifted, C.step_function_eq_cell_ae (-f) (g := fun ω => -f' ω) hf'.neg en, e]
    exact h _ hE
  · intro h E hE
    let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top C.ν E) (1 : ℝ)
    have eval_shifted : f =ᵐ[C.ν] E.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    have hm : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -E.indicator (fun _ => (1 : ℝ)) ω :=
      (Lp.coeFn_neg f).trans (eval_shifted.mono fun ω hω => by simp [hω])
    have k := ((C.embedding_negation_positive f).equality_characterization S).1 (h f) (1 / 2) (by
      rw [C.marginal_eq_pushforward, Measure.map_congr eval_shifted, Measure.map_apply hm (measurableSet_singleton _)]
      convert measure_empty (μ := C.ν)
      ext ω
      by_cases hω : ω ∈ E <;> norm_num [hω])
    rw [C.step_function_eq_cell_ae f hm eval_shifted,
      C.step_function_eq_cell_ae (-f) (g := fun ω => -E.indicator (fun _ => (1 : ℝ)) ω) hm.neg en] at k
    convert k using 4 <;> ext ω <;> by_cases hω : ω ∈ E <;> norm_num [hω]

theorem step_triple_condition (f g : Lp ℝ 2 C.ν) : good_matrix_predicate (C.tag_of f) (C.tag_of (-f)) (C.tag_of g) := fun a => by
  obtain ⟨g', hg', eg⟩ := C.tov_nonempty g
  rw [C.step_function_eq_cell_ae g hg' eg]
  exact (C.equality_characterization _).1 (C.cell_is_positive (threshold_time hg' a)) f
private theorem step_of_shift_preserves_positivity {z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, C.is_orthogonal_at_level (z.step a)) (f : Lp ℝ 2 C.ν)
    (a : ℝ) : C.is_orthogonal_at_level ((z ⊞₂ C.tag_of f).step a) :=
  (C.equality_characterization _).2 fun k =>
    (C.embedding_negation_positive k).between_add_closed (fun b => (C.equality_characterization _).1 (h b) k) (C.step_triple_condition k f) a

section joint_entropy_with_auxiliary
variable {z : step_function_structure_entropy_decomposition_determinant L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (coupling_measure : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include coupling_measure hg eg

private theorem shift_map_formula : joint_step_measure z (C.tag_of g) = μ.map fun p => (p.2, g' p.1) := by
  refine joint_measure_uniqueness _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  have e : (fun p : Ω × ℝ => (p.2, g' p.1)) ⁻¹' (Set.Ici a ×ˢ Set.Ici b) =
      {ω | b ≤ g' ω} ×ˢ Set.Ici a := by
    ext; simp [and_comm]
  rw [e, coupling_measure _ _ (threshold_time hg b), C.step_function_eq_cell_ae g hg eg, inf_comm]

private theorem of_smul_sup : (z ⊞₂ C.tag_of g).measure_m_equals_opaque_constant = μ.map fun p => p.2 + g' p.1 := by
  rw [subadditive_step_coupling_identity (fun a b => step_inf_le_join_step z (C.tag_of g) a b) (sup_additivity_of_v _ _).le,
    C.shift_map_formula coupling_measure g hg eg,
    Measure.map_map measurable_add (by fun_prop)]
  rfl

private theorem shift_step_inequality (h : ∀ a, C.is_orthogonal_at_level (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.tag_of g).step b) := by
  set w := z ⊞₂ C.tag_of g
  have key : ∀ b' δ, 0 < δ →
      μ.real {p | p.1 ∈ E ∧ b' + δ ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ w.step b') := by
    intro b' δ hδ
    obtain ⟨m, remainder_bound, hm⟩ := C.exists_measure_from_positive (C.step_of_shift_preserves_positivity h g b')
    have : IsFiniteMeasure m := isFiniteMeasure_of_le C.ν remainder_bound
    have hs := measurable_filtration_measure.coupling_shift_bound (ν := m) (μ := μ) hg hδ (b := b')
      (fun s E' h_k_exists_3 hsg => by
        refine real_le_of_real_le ?_
        rw [coupling_measure _ _ h_k_exists_3, hm _ h_k_exists_3]
        refine valued_lattice.strict.monotone (le_inf ((le_inf inf_le_right (inf_le_left.trans ?_)).trans
          (by simpa using step_inf_le_join_step z (C.tag_of g) (b' - s) s)) inf_le_left)
        rw [C.step_function_eq_cell_ae g hg eg]; exact C.cell_monotone_subset_cell_fiber_decomposition_3 h_k_exists_3 (threshold_time hg s) hsg) hE
    have := ENNReal.toReal_mono (measure_ne_top m E) hs
    rwa [← measureReal_def, ← measureReal_def, hm _ hE, inf_comm] at this
  have hanti : Antitone fun n : ℕ => C.cell E ⊓ w.step (b - 2 * (1 / ((n : ℝ) + 1))) :=
    fun n k hnk => inf_le_inf_left _ (w.anti (by gcongr))
  obtain ⟨B, hB, hlim⟩ := valued_lattice.down _ hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact val_nonneg_orthogonal_pair_lattice_steps_3 _⟩
  have b_le_g_sub_u : B ≤ C.cell E ⊓ w.step b := by
    refine le_inf ((hB 0).trans inf_le_left) ?_
    rw [w.left b]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (b - c) / 2 by linarith [Set.mem_Iio.1 hc])
    exact (hB n).trans (inf_le_right.trans (w.anti (by linarith)))
  refine le_trans (ge_of_tendsto' hlim fun n => ?_) (valued_lattice.strict.monotone b_le_g_sub_u)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (key (b - 2 * (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
  rintro p ⟨h1, h2⟩
  exact ⟨h1, le_trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]) h2⟩

private theorem shift_step_equality (h : ∀ a, C.is_orthogonal_at_level (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.tag_of g).step b) := by
  have l1 := C.shift_step_inequality coupling_measure g hg eg h hE b
  have choice_q_H_pi_bound := C.shift_step_inequality coupling_measure g hg eg h hE.compl b
  have hm : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have tot : μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} + μ.real {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} =
      val ((z ⊞₂ C.tag_of g).step b) := by
    have hd : Disjoint {p : Ω × ℝ | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      Set.disjoint_left.2 fun p h1 h2 => h2.1 h1.1
    have hB : MeasurableSet {p : Ω × ℝ | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      (measurable_fst hE.compl).inter (measurableSet_le measurable_const hm)
    rw [← measureReal_union hd hB, ← real_icI_eq_val_step,
      C.of_smul_sup coupling_measure g hg eg, map_measureReal_apply hm measurableSet_Ici]
    congr 1
    ext p
    by_cases hp : p.1 ∈ E <;> simp [hp]
  have split := C.cell_additivity_disjoint (C.step_of_shift_preserves_positivity h g b) hE hE.compl disjoint_compl_right
  rw [Set.union_compl_self, C.cell_univ_eq_top, inf_top_eq] at split
  rw [inf_comm] at l1 choice_q_H_pi_bound ⊢
  linarith
end joint_entropy_with_auxiliary

theorem exists_coupling_measure_cell_decomposable_measure {z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, C.is_orthogonal_at_level (z.step a)) :
    ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.measure_m_equals_opaque_constant ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, joint_step_measure (C.tag_of f) (z ⊞₂ C.tag_of g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m remainder_bound hm using fun a => C.exists_measure_from_positive (h a)
  have (a : ℝ) : IsFiniteMeasure (m a) := isFiniteMeasure_of_le C.ν (remainder_bound a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE => real_le_of_real_le (by
    rw [hm b E hE, hm a E hE]; exact valued_lattice.strict.monotone (inf_le_inf_right _ (z.anti hab)))
  have hρ : ∀ a, (m a).real Set.univ = z.measure_m_equals_opaque_constant.real (Set.Ici a) := fun a => by
    rw [hm a _ MeasurableSet.univ, C.cell_univ_eq_top, inf_top_eq, real_icI_eq_val_step]
  have hu : C.ν.real Set.univ = z.measure_m_equals_opaque_constant.real Set.univ := by rw [marginal_total_mass, C.val_eq_M_val]
  obtain ⟨μ, hfst, approximation_bound_6⟩ := measurable_filtration_measure.existence_of_coupling_measure_measurable_filtration_measure remainder_bound anti hρ hu
  have hfin : IsFiniteMeasure μ := by
    rw [← Measure.isFiniteMeasure_map_iff measurable_fst.aemeasurable, hfst]; infer_instance
  have coupling_measure : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) :=
    fun E a hE => by rw [measureReal_def, approximation_bound_6 E a hE, ← measureReal_def, hm a E hE, inf_comm]
  have hsnd : μ.map Prod.snd = z.measure_m_equals_opaque_constant := by
    refine (marginal_measure_uniqueness z fun a => ?_).symm
    rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod,
      coupling_measure _ _ MeasurableSet.univ, C.cell_univ_eq_top, top_inf_eq]
  refine ⟨μ, hfin, hfst, hsnd, coupling_measure, fun f g => ?_⟩
  obtain ⟨f', hf', eval_shifted⟩ := C.tov_nonempty f
  obtain ⟨g', hg', eg⟩ := C.tov_nonempty g
  have lift : ∀ {u v : Ω → ℝ}, u =ᵐ[C.ν] v → ∀ᵐ p ∂μ, u p.1 = v p.1 := fun huv =>
    ae_of_ae_map measurable_fst.aemeasurable (by rwa [hfst])
  rw [Measure.map_congr (g := fun p => (f' p.1, p.2 + g' p.1)) (by
    filter_upwards [lift eval_shifted, lift eg] with p h1 h2 using by rw [h1, h2])]
  refine joint_measure_uniqueness _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.step_function_eq_cell_ae f hf' eval_shifted, ← C.shift_step_equality coupling_measure g hg' eg h (threshold_time hf' a) b]
  rfl

theorem shift_additivity_cell_decomposable_measure {z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, C.is_orthogonal_at_level (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.tag_of f ⊞₂ C.tag_of g = z ⊞₂ C.tag_of (f + g) ∧ ∀ a, C.is_orthogonal_at_level ((z ⊞₂ C.tag_of f).step a) := by
  refine ⟨?_, C.step_of_shift_preserves_positivity h f⟩
  rw [C.lp_to_step_additive]
  exact (C.embedding_negation_positive g).smooth_add_assoc (fun b => (C.equality_characterization _).1 (h b) g) (C.step_triple_condition g f)

def cell_complex_map {L' : Type*} [valued_complete_lattice L'] (φ : BoundedLatticeHom L L') (boolean_component_weight : ∀ a, val (φ a) = val a) :
    measure_cell_structure Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  cell_univ_eq_top := by rw [C.cell_univ_eq_top]; exact φ.map_top'
  cell_inter_inf E F hE hF := by rw [C.cell_inter_inf E F hE hF]; exact φ.map_inf' _ _
  cell_additive E F hE hF := by rw [C.cell_additive E F hE hF]; exact φ.map_sup' _ _
  cell_measure_eq E hE := by simp only [boolean_component_weight, C.cell_measure_eq E hE]
def preimage_2 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : measure_cell_structure Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cell_univ_eq_top := by simp only [Set.preimage_univ, C.cell_univ_eq_top]
  cell_inter_inf E F hE hF := by rw [Set.preimage_inter]; exact C.cell_inter_inf _ _ (hπ hE) (hπ hF)
  cell_additive E F hE hF := by rw [Set.preimage_union]; exact C.cell_additive _ _ (hπ hE) (hπ hF)
  cell_measure_eq E hE := by rw [C.cell_measure_eq _ (hπ hE), map_measureReal_apply hπ hE]
end measure_cell_structure

end entropy_decomposition_determinant
