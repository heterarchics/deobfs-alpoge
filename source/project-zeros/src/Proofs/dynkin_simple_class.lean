module

public import Proofs.measurable_function_basics

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_stable_part
variable {K : Type} [Field K] {X : Type} [extended_sum_with_sigma : MeasurableSpace X]

structure ring_like_structure_on_relation (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, countably_valued_measurable f → countably_valued_measurable g → P f → P g → P (f + g)
  mul : ∀ f g, countably_valued_measurable f → countably_valued_measurable g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, countably_valued_measurable f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), countably_valued_measurable f → (∀ n, countably_valued_measurable (g n)) → (∀ n, P (g n)) →
    (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace ring_like_structure_on_relation
variable {P : (X → K) → Prop} (h : ring_like_structure_on_relation P) {E F : Set X}
include h

theorem zero_2 : P 0 := by
  simpa using h.smul 0 1 (.const 1) h.one

theorem complement_indicator_in_class (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have hs := countably_valued_measurable.pred_dom_indicator (K := K) hE
  convert h.add 1 _ (.const 1) (hs.map ((-1 : K) • ·)) h.one (h.smul _ _ hs pE) using 1
  simp [Set.indicator_compl, sub_eq_add_neg]; rfl

theorem convex_inter (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (F_j_maps_into_G : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.pred_dom_indicator hE) (.pred_dom_indicator hF) pE F_j_maps_into_G

theorem conj_condition_union (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1))
    (F_j_maps_into_G : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  simpa [← Set.compl_union] using
    h.complement_indicator_in_class (hE.compl.inter hF.compl) (h.convex_inter hE.compl hF.compl (h.complement_indicator_in_class hE pE) (h.complement_indicator_in_class hF F_j_maps_into_G))

theorem countable_union_indicator_in_class {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n))
    (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have key n : MeasurableSet (Set.accumulate E n) ∧ P ((Set.accumulate E n).indicator 1) := by
    induction n with
    | zero => simpa [Set.accumulate_zero_nat] using ⟨hE 0, pE 0⟩
    | succ n ih => simpa using ⟨ih.1.union (hE _), h.conj_condition_union ih.1 (hE _) ih.2 (pE _)⟩
  refine h.lim _ _ (.pred_dom_indicator (.iUnion hE)) (fun n => .pred_dom_indicator (key n).1) (fun n => (key n).2)
    fun x => ?_
  by_cases hx : x ∈ ⋃ n, E n
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [hx, Set.mem_accumulate.2 ⟨k, hn, hk⟩]
  · exact .of_forall fun n => by simp_all

theorem pred_dom_indicator {𝒢 : Set (Set X)} (gen : extended_sum_with_sigma = .generateFrom 𝒢)
    (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) :=
  MeasurableSpace.generateFrom_induction (p := fun t _ => P (t.indicator 1)) 𝒢
    (fun t ht _ => basic t ht) (by simp; exact h.zero_2) (fun t ht => h.complement_indicator_in_class (gen.ge _ ht))
    (fun s hs => h.countable_union_indicator_in_class fun n => gen.ge _ (hs n)) E (gen.le _ hE)

theorem pair_finite_instance (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : countably_valued_measurable f)
    (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact h.zero_2
  | insert c s hc ih =>
    have hE := hf.measurable_coe_x c
    convert h.add _ _ ((countably_valued_measurable.pred_dom_indicator hE).map (c • ·)) (hf.map _)
      (h.smul c _ (.pred_dom_indicator hE) (ind _ hE)) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : extended_sum_with_sigma = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    {f : X → K} (hf : countably_valued_measurable f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.min_as_double_indicator_sum.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => ((Finset.range n).image c : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.pair_finite_instance (fun _ => h.pred_dom_indicator gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ (Set.mem_range_self x)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem
    (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩)) _
end ring_like_structure_on_relation

theorem ring_like_structure_on_relation.dense_indicator_extension {P : (ℝ → K) → Prop} (h : ring_like_structure_on_relation P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : countably_valued_measurable f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.convex_inter measurableSet_Ici measurableSet_Ici.compl (basic a ha)
    (h.complement_indicator_in_class measurableSet_Ici (basic b hb))

theorem seminorm_limit_convergence {M : finite_strict_complete_distance.{0} K} (C : measure_cell_structure X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K}
    (hf : countably_valued_measurable f)
    (hg : ∀ n, countably_valued_measurable (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => finite_strict_complete_distance.rank_in_subset (simple_func_integral C (g n) - simple_func_integral C f)) atTop (𝓝 0) := by
  simp only [simple_func_integral_difference_real_measure (hg _) hf, measureReal_def]
  have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν
    (fun n => ((hg n).map₂ hf (· ≠ ·)).measurable_coe_x True) fun x => (lim x).mono fun n hn => by simp [hn]
  simpa [Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa using this)

end entropy_decomposition_determinant.module_map_teichmuller.graded_stable_part
