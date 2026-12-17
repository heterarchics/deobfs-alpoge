module

public import Proofs.lattice_eval_norm_properties
import Proofs.cone_isometry_inner_product
import Proofs.filtration_top_measurable
import Proofs.step_function_infimum
import Proofs.all_moments_integrable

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
theorem cell_empty_eq_bot : C.cell ∅ = ⊥ := valued_complete_lattice.val_nonpos_eq_bot (by rw [C.cell_measure_eq _ .empty]; simp)
theorem cell_monotone_ae {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine valued_lattice.le_of_rel_nonpos_modular_lattice_metric_2 (sub_nonpos.2 ?_)
  rw [← C.cell_inter_inf E F hE hF, C.cell_measure_eq E hE, C.cell_measure_eq _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem cell_monotone_subset_cell_fiber_decomposition_2 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cell_monotone_ae hE hF h.eventuallyLE
private theorem cell_ae_eq_implies_eq {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.cell_monotone_ae hE hF h.le).antisymm (C.cell_monotone_ae hF hE h.symm.le)
private theorem val_eq_M_val : top_val L = C.ν.real Set.univ := by rw [top_val, ← C.cell_univ_eq_top, C.cell_measure_eq _ .univ]
private theorem cell_disjoint_cell_decomposable_measure_2 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.cell_inter_inf E F hE hF, h.inter_eq, C.cell_empty_eq_bot]
theorem cell_complement_isCompl {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.cell_disjoint_cell_decomposable_measure_2 hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.cell_additive _ _ hE hE.compl, Set.union_compl_self, C.cell_univ_eq_top]⟩
theorem cell_countable_union {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have image_measurable_set : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.cell_additive _ _ (image_measurable_set n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (valued_lattice.val_antisymm (iSup_le fun n => C.cell_monotone_subset_cell_fiber_decomposition_2 (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.cell_measure_eq _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.cell_measure_eq _ (image_measurable_set n)).ge.trans (valued_lattice.val_monotone_modular_lattice_metric_2 (finite n))
theorem cell_countable_inter {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have image_measurable_set : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.cell_inter_inf _ _ (image_measurable_set n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine valued_lattice.val_antisymm (le_iInf fun n => C.cell_monotone_subset_cell_fiber_decomposition_2 (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.cell_measure_eq _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (image_measurable_set n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (valued_lattice.val_monotone_modular_lattice_metric_2 (finite n)).trans (C.cell_measure_eq _ (image_measurable_set n)).le
private theorem cell_sublevel_set_cauchy {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    step_function_props fun a => C.cell {ω | a ≤ g ω} := by
  refine measurable_filtration_measure.antitone_measure_continuity (fun a b hab => C.cell_monotone_subset_cell_fiber_decomposition_2 (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.cell_measure_eq _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.val_eq_M_val
theorem compose_step_is_monotone (f : Lp ℝ 2 C.ν) :
    step_function_props fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.cell_sublevel_set_cauchy (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def tag_of (f : Lp ℝ 2 C.ν) : step_function_structure_entropy_decomposition_determinant L := step_function_structure_entropy_decomposition_determinant.of_le_pow_two (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.compose_step_is_monotone f)
theorem to_stepFunction_ae_eq (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.tag_of f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.cell_ae_eq_implies_eq ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact congrArg (a ≤ ·) (h₂.symm.trans h₁)
private theorem step_three {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem Lp_has_measurable_rep (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem Lp_pair_aemeasurable (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem char_fn_map_pair (f g : Lp ℝ 2 C.ν) : joint_step_measure (C.tag_of f) (C.tag_of g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, integer_valued_index_function⟩ := C.Lp_has_measurable_rep f
  obtain ⟨g', hg, eg⟩ := C.Lp_has_measurable_rep g
  rw [Measure.map_congr (integer_valued_index_function.prodMk eg)]
  refine pair_measure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.to_stepFunction_ae_eq f hf integer_valued_index_function,
    C.to_stepFunction_ae_eq g hg eg, ← C.cell_inter_inf _ _ (step_three hf a) (step_three hg b), C.cell_measure_eq _ ((step_three hf a).inter (step_three hg b))]
  rfl
theorem to_stepFunction_marginal_measure (f : Lp ℝ 2 C.ν) : (C.tag_of f).ad_equiv_t_scalar_action = C.ν.map f := by
  rw [ad_equiv_t_scalar_action, char_fn_map_pair, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.Lp_pair_aemeasurable f f)]
  rfl
theorem to_stepFunction_isometry : Isometry C.tag_of := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [rep_distance_squared, char_fn_map_pair, integral_map (C.Lp_pair_aemeasurable f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem to_stepFunction_zero : C.tag_of 0 = 0 := by
  ext a
  rw [C.to_stepFunction_ae_eq 0 measurable_zero (Lp.coeFn_zero ..), zero_step_eq_ite]
  split_ifs with h <;> simp [h, C.cell_univ_eq_top, C.cell_empty_eq_bot]
private theorem to_stepFunction_add_smul_inner (f g : Lp ℝ 2 C.ν) : C.tag_of (f + g) = C.tag_of f ⊞₂ C.tag_of g ∧
    inner_product_def (C.tag_of f) (C.tag_of g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.tag_of ((a : ℝ) • f) = a • C.tag_of f :=
  cone_isometry_preserves_inner_product (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.to_stepFunction_isometry.dist_eq v w) C.to_stepFunction_zero trivial trivial
theorem to_stepFunction_add (f g : Lp ℝ 2 C.ν) : C.tag_of (f + g) = C.tag_of f ⊞₂ C.tag_of g := (C.to_stepFunction_add_smul_inner f g).1
theorem to_stepFunction_smul (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.tag_of ((c : ℝ) • f) = c • C.tag_of f := (C.to_stepFunction_add_smul_inner f f).2.2 c
theorem inner_product_preserved_by_embedding (f g : Lp ℝ 2 C.ν) : inner_product_def (C.tag_of f) (C.tag_of g) = inner ℝ f g := (C.to_stepFunction_add_smul_inner f g).2.1
theorem embedding_negation_property (f : Lp ℝ 2 C.ν) : is_orthogonal_pair (C.tag_of f) (C.tag_of (-f)) := by
  rw [is_orthogonal_pair, ← to_stepFunction_add, add_neg_cancel, to_stepFunction_zero]
theorem embedding_triple_property (f g : Lp ℝ 2 C.ν) : good_matrix_predicate (C.tag_of f) (C.tag_of (-f)) (C.tag_of g) :=
  ((C.embedding_negation_property f).step_decomposition_iff _).2 (by rw [inner_product_preserved_by_embedding, inner_product_preserved_by_embedding, inner_neg_right, add_neg_cancel])
def is_orthogonal_at_level (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cell_is_decomposable {E : Set Ω} (hE : MeasurableSet E) : C.is_orthogonal_at_level (C.cell E) := fun F hF => by
  rw [← C.cell_inter_inf E F hE hF, ← C.cell_inter_inf E _ hE hF.compl, ← C.cell_additive _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem interleave_sequence_property (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  measurable_filtration_measure.interleave_sequence_property (C.cell_complement_isCompl hE).disjoint S
private theorem val_subadditive_under_decomposable {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.cell_inter_inf E F hE hF, C.cell_inter_inf E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.interleave_sequence_property _ hF]
  exact measurable_filtration_measure.meet_preserves_decomposition (C.cell_complement_isCompl hF).disjoint h (C.cell_is_decomposable hE F hF)
private theorem val_superadditive_disjoint (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.cell_additive E F hE hF]
  exact measurable_filtration_measure.disjoint_meet_val_subadditivity (C.cell_disjoint_cell_decomposable_measure_2 hE hF h) S
private theorem decomposable_gives_measure {S : L} (h : C.is_orthogonal_at_level S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (valued_lattice.val_monotone_modular_lattice_metric_2 inf_le_right).trans (C.cell_measure_eq E hE).le
  obtain ⟨μ, _, hμ⟩ := extend_additive_set_function_to_measure C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => valued_complete_lattice.padic_val_nonneg_from_norm_bound _) le
    fun E F hE hF disjoint_spans_preserved => by
      refine le_antisymm ?_ (C.val_superadditive_disjoint S hE hF disjoint_spans_preserved)
      have := C.val_subadditive_under_decomposable (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left disjoint_spans_preserved.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem integral_represents_bilinear_form {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    inner_product_def (is_unit_of_is_unit_submodule S) (C.tag_of f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.Lp_has_measurable_rep f
  have law : (project_x ⊥ S (C.tag_of f)).ad_equiv_t_scalar_action = μ.map g := unique_by_step _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, valued_complete_lattice.interval_val_eq_sub, interval_map_step_formula, valued_complete_lattice.val_bot, sub_zero, sup_bot_eq,
      C.to_stepFunction_ae_eq f hg e, inf_comm]
    exact hμ _ (step_three hg a)
  have mean := val_apply_subtraction ⊥ S (C.tag_of f)
  rw [step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2, sub_zero, step_function_structure_entropy_decomposition_determinant.step_mean, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem stab_iff_stabilizes_all_pi (S : L) : C.is_orthogonal_at_level S ↔ ∀ f, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (C.tag_of f) (C.tag_of (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.decomposable_gives_measure h
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, C.integral_represents_bilinear_form le hμ, C.integral_represents_bilinear_form le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have image_measurable_set : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have integer_valued_index_function : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.tag_of f).ad_equiv_t_scalar_action {1 / 2} = 0 := by
      rw [to_stepFunction_marginal_measure, Measure.map_congr integer_valued_index_function, Measure.map_apply image_measurable_set (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.embedding_negation_property f).stab_iff_stabilizes_all_pi S).1 (h f) _ atom
    rw [C.to_stepFunction_ae_eq f image_measurable_set integer_valued_index_function, C.to_stepFunction_ae_eq (-f) image_measurable_set.neg ((Lp.coeFn_neg f).trans integer_valued_index_function.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem step_of_sup_decomposable {z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, C.is_orthogonal_at_level (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.is_orthogonal_at_level ((z ⊞₂ C.tag_of f).step a) :=
  (C.stab_iff_stabilizes_all_pi _).2 fun k =>
    (C.embedding_negation_property k).mirror_add (fun b => (C.stab_iff_stabilizes_all_pi _).1 (h b) k) (C.embedding_triple_property k f) a
section joint_entropy_with_auxiliary
variable {z : step_function_structure_entropy_decomposition_determinant L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (coupling_measure : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include coupling_measure hg eg
private theorem of_sup_is_mapped_measure : (z ⊞₂ C.tag_of g).ad_equiv_t_scalar_action = μ.map fun p => p.2 + g' p.1 := by
  have pair : joint_step_measure z (C.tag_of g) = μ.map fun p => (p.2, g' p.1) := pair_measure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.to_stepFunction_ae_eq g hg eg, inf_comm,
      ← coupling_measure _ _ (step_three hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [sup_convolution_vdistribution_formula, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem measure_bound_by_val_step (h : ∀ a, C.is_orthogonal_at_level (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.tag_of g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.tag_of g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.decomposable_gives_measure (C.step_of_sup_decomposable h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have consistent_selection_sum := measurable_filtration_measure.shifted_level_set_bound (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at consistent_selection_sum
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) consistent_selection_sum
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((coupling_measure F _ hF).le.trans ?_)
    refine le_trans (valued_lattice.val_monotone_modular_lattice_metric_2 (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := step_infimum_bounded_by_sum_step z (C.tag_of g) (b - δ - s) s
    rw [sub_add_cancel, C.to_stepFunction_ae_eq g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.cell_monotone_subset_cell_fiber_decomposition_2 hF (step_three hg s) hs))).trans add
  have lim := ((measurable_filtration_measure.tendsto_icci_measure_approximation (ρ := (z ⊞₂ C.tag_of g).ad_equiv_t_scalar_action) b).sub_const
    (val ((z ⊞₂ C.tag_of g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.tag_of g).step b))
  simp only [real_icI_eq_val_step, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, valued_lattice.inf_val_difference_bound (C.cell E) ((z ⊞₂ C.tag_of g).anti (sub_le_self b pos.le))]
private theorem measure_equals_val_step (h : ∀ a, C.is_orthogonal_at_level (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.tag_of g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.measure_bound_by_val_step coupling_measure g hg eg h hE b
  have outward_set := C.measure_bound_by_val_step coupling_measure g hg eg h hE.compl b
  have parts := (measurable_filtration_measure.disjoint_meet_val_subadditivity (C.cell_complement_isCompl hE).disjoint ((z ⊞₂ C.tag_of g).step b)).trans
    (valued_lattice.val_monotone_modular_lattice_metric_2 inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← real_icI_eq_val_step, C.of_sup_is_mapped_measure coupling_measure g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl outward_set))))
end joint_entropy_with_auxiliary
theorem main_existence_coupling_measure {z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, C.is_orthogonal_at_level (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.ad_equiv_t_scalar_action ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, joint_step_measure (C.tag_of f) (z ⊞₂ C.tag_of g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.decomposable_gives_measure (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((valued_lattice.val_monotone_modular_lattice_metric_2 (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := measurable_filtration_measure.exists_product_measure_with_marginal_and_level_sets le anti (ρ := z.ad_equiv_t_scalar_action)
    (fun a => by rw [hm a _ .univ, C.cell_univ_eq_top, inf_top_eq, real_icI_eq_val_step]) (by rw [real_univ_eq_total, C.val_eq_M_val])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have coupling_measure : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (unique_by_step z fun a => ?_).symm, coupling_measure, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, coupling_measure _ _ .univ, C.cell_univ_eq_top,
      top_inf_eq]
  obtain ⟨f', hf, integer_valued_index_function⟩ := C.Lp_has_measurable_rep f
  obtain ⟨g', hg, eg⟩ := C.Lp_has_measurable_rep g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact integer_valued_index_function.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine pair_measure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.to_stepFunction_ae_eq f hf integer_valued_index_function]
  exact C.measure_equals_val_step coupling_measure g hg eg h (step_three hf a) b
theorem free_convolution_additivity {z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a, C.is_orthogonal_at_level (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.tag_of f ⊞₂ C.tag_of g = z ⊞₂ C.tag_of (f + g) ∧ ∀ a, C.is_orthogonal_at_level ((z ⊞₂ C.tag_of f).step a) :=
  ⟨by rw [(C.embedding_negation_property g).add_assoc_under_relation (fun a => (C.stab_iff_stabilizes_all_pi _).1 (h a) g) (C.embedding_triple_property g f), to_stepFunction_add],
    C.step_of_sup_decomposable h f⟩
def Tag_map_monotone {L' : Type*} [valued_complete_lattice L'] (φ : BoundedLatticeHom L L') (ratio_le_sum_cross : ∀ a, val (φ a) = val a) : measure_cell_structure Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  cell_univ_eq_top := by rw [C.cell_univ_eq_top]; exact φ.map_top'
  cell_inter_inf E F hE hF := by rw [C.cell_inter_inf E F hE hF]; exact φ.map_inf' _ _
  cell_additive E F hE hF := by rw [C.cell_additive E F hE hF]; exact φ.map_sup' _ _
  cell_measure_eq E hE := by rw [ratio_le_sum_cross, C.cell_measure_eq E hE]
def reindex_T {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : measure_cell_structure Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cell_univ_eq_top := C.cell_univ_eq_top
  cell_inter_inf E F hE hF := C.cell_inter_inf _ _ (hπ hE) (hπ hF)
  cell_additive E F hE hF := C.cell_additive _ _ (hπ hE) (hπ hF)
  cell_measure_eq E hE := by rw [C.cell_measure_eq _ (hπ hE), map_measureReal_apply hπ hE]
end measure_cell_structure

end entropy_decomposition_determinant
