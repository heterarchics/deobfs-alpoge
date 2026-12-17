module

public import Proofs.simple_func_measurable

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_stable_part
variable {K : Type} [Field K] {X : Type} [zero_constant_coeff_in_span_vars : MeasurableSpace X]

structure ring_like_structure_on_relation (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, countably_valued_measurable f → countably_valued_measurable g → P f → P g → P (f + g)
  mul : ∀ f g, countably_valued_measurable f → countably_valued_measurable g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, countably_valued_measurable f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), countably_valued_measurable f → (∀ n, countably_valued_measurable (g n)) → (∀ n, P (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace ring_like_structure_on_relation
variable {P : (X → K) → Prop} (h : ring_like_structure_on_relation P) {E F : Set X}
include h

theorem zero_2 : P 0 := by simpa using h.smul 0 1 (countably_valued_measurable.const 1) h.one

theorem fin_disjoint_extension (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have simp := countably_valued_measurable.admissible_indicator (K := K) hE
  have := h.add _ _ (countably_valued_measurable.const 1) (simp.map ((-1 : K) • ·)) h.one (h.smul (-1) _ simp pE)
  rwa [Set.indicator_compl, sub_eq_add_neg, ← neg_one_smul K]

theorem stab_inter (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (predicate_pullback_along_sigma : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.admissible_indicator hE) (.admissible_indicator hF) pE predicate_pullback_along_sigma

theorem stab_union (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (predicate_pullback_along_sigma : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.fin_disjoint_extension (hE.compl.inter hF.compl) (h.stab_inter hE.compl hF.compl (h.fin_disjoint_extension hE pE) (h.fin_disjoint_extension hF predicate_pullback_along_sigma))

theorem is_g_invariant_measurable_iUnion {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have image_measurable_set : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  refine h.lim _ (fun n => (Set.accumulate E n).indicator 1) (.admissible_indicator (.iUnion hE)) (fun n => .admissible_indicator (image_measurable_set n))
    (fun n => ?_) fun x => ?_
  · induction n with
    | zero => simpa using pE 0
    | succ n ih => rw [Set.accumulate_succ]; exact h.stab_union (image_measurable_set n) (hE _) ih (pE _)
  · by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_accumulate.2 ⟨k, hn, hk⟩)]
    · refine .of_forall fun n => ?_
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hn => hx (Set.accumulate_subset_iUnion n hn)]

theorem admissible_indicator {𝒢 : Set (Set X)} (gen : zero_constant_coeff_in_span_vars = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) := by
  have image_measurable_set : ∀ {E}, MeasurableSet[.generateFrom 𝒢] E → MeasurableSet E := fun hE => gen.ge _ hE
  replace hE : MeasurableSet[.generateFrom 𝒢] E := gen.le _ hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact basic E hE
  | empty => simpa [Pi.zero_def] using h.zero_2
  | compl E hE ih => exact h.fin_disjoint_extension (image_measurable_set hE) ih
  | iUnion E hE ih => exact h.is_g_invariant_measurable_iUnion (fun n => image_measurable_set (hE n)) ih

theorem finite_2 (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : countably_valued_measurable f) (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using h.zero_2
  | insert c s hc ih =>
    have simp := countably_valued_measurable.admissible_indicator (K := K) (hf.image_measurable_set c)
    convert h.add _ _ (simp.map (c • ·)) (hf.map _) (h.smul c _ simp (ind _ (hf.image_measurable_set c))) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : zero_constant_coeff_in_span_vars = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1)) {f : X → K}
    (hf : countably_valued_measurable f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.homogeneous_independent_count_bound.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => (((Finset.range n).image c : Finset K) : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.finite_2 (fun _ => h.admissible_indicator gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ ⟨x, rfl⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem (by simpa using ⟨k, hn, hk⟩) _
end ring_like_structure_on_relation

theorem ring_like_structure_on_relation.predicate_dense_set_extension {P : (ℝ → K) → Prop} (h : ring_like_structure_on_relation P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : countably_valued_measurable f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.stab_inter measurableSet_Ici measurableSet_Ici.compl (basic a ha) (h.fin_disjoint_extension measurableSet_Ici (basic b hb))

theorem integral_tendsto_zero {M : finite_strict_complete_distance.{0} K} (C : measure_cell_structure X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K} (hf : countably_valued_measurable f)
    (hg : ∀ n, countably_valued_measurable (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => finite_strict_complete_distance.rank_in_subset (simple_func_integral C (g n) - simple_func_integral C f)) atTop (𝓝 0) := by
  have := C.fin
  have image_measurable_set : ∀ n, MeasurableSet {x | g n x ≠ f x} := fun n => by
    simpa [Set.preimage] using ((hg n).map₂ hf (· ≠ ·)).image_measurable_set True
  have zero := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν image_measurable_set
    fun x => (lim x).mono fun n hn => by simp [hn]
  rw [measure_empty] at zero
  simp only [simple_func_integral_measure_diff (hg _) hf]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero

end entropy_decomposition_determinant.module_map_teichmuller.graded_stable_part
