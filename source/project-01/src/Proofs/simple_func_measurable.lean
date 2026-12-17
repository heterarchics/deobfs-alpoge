module

public import Proofs.step_function_shift_equiv
public import Proofs.coupling_step_functions
import Proofs.measurable_cell_fibers
import Proofs.step_valuation_summability
import Proofs.orthogonal_pair_congruence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure countably_valued_measurable {β : Type} (f : X → β) : Prop where
  image_measurable_set : ∀ k, MeasurableSet (f ⁻¹' {k})
  homogeneous_independent_count_bound : (Set.range f).Countable
namespace countably_valued_measurable
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem countably_valued_measurable_preimage (hf : countably_valued_measurable f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  cell_fiber_decomposition.measurable_preimage_countable_range_cell_fiber_decomposition_2 hf.image_measurable_set hf.homogeneous_independent_count_bound T
theorem const (k : β) : countably_valued_measurable fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : countably_valued_measurable f) {h : Y → X} (hh : Measurable h) : countably_valued_measurable (f ∘ h) :=
  ⟨fun k => hh (hf.image_measurable_set k), hf.homogeneous_independent_count_bound.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : countably_valued_measurable f) (φ : β → γ) : countably_valued_measurable fun x => φ (f x) :=
  ⟨fun k => hf.countably_valued_measurable_preimage (φ ⁻¹' {k}), (hf.homogeneous_independent_count_bound.image φ).mono (Set.range_comp φ f).le⟩
private theorem computable_pair_computable_function_closure_5_2 (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) : countably_valued_measurable fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.image_measurable_set k.1).inter (hg.image_measurable_set k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.homogeneous_independent_count_bound.prod hg.homogeneous_independent_count_bound).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) (φ : β → γ → δ) : countably_valued_measurable fun x => φ (f x) (g x) :=
  (hf.computable_pair_computable_function_closure_5_2 hg).map fun k => φ k.1 k.2
theorem simple_func_int_valued {h : X → ℤ} (hh : Measurable h) : countably_valued_measurable h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem admissible_indicator {E : Set X} (hE : MeasurableSet E) : countably_valued_measurable (E.indicator (1 : X → K)) := by
  classical
  have prop : countably_valued_measurable fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end countably_valued_measurable

section Cell
variable (C : measure_cell_structure X (M.Sub Unit))
private theorem exists_sum_over_fintype {e : Set X → weighted_family M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → implies_of_pred (e E) = C.cell E) {f : X → K} (hf : countably_valued_measurable f) :
    ∃ u : weighted_family M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := finite_strict_complete_distance.summable_family_has_limit (fun k => k • e (f ⁻¹' {k}))
    ((cell_fiber_decomposition.summable_measure_of_fibers C.ν hf.image_measurable_set).of_nonneg_of_le (fun _ => finite_strict_complete_distance.step_norm_nonneg _) fun k =>
      (finite_strict_complete_distance.rank_mono_2 ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_smul_le_submodule_lattice_operations_2 k _ ⊤).trans (image _ (hf.image_measurable_set k)).le)).trans
        (C.cell_measure_eq _ (hf.image_measurable_set k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (norm_zero_of_tendsto_zero_bound hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := support_eq_bot_iff_2.1 ((image _ .empty).trans C.cell_empty_eq_bot)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.image_measurable_set k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.image_measurable_set j) hE,
      Set.eq_empty_of_forall_notMem (s := _ ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (finite_strict_complete_distance.step_norm_mul_bound _ _).1
theorem simple_func_integral_exists : ∃ F : (X → K) → weighted_family M, F 1 = 1 ∧
    (∀ f g, countably_valued_measurable f → countably_valued_measurable g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, countably_valued_measurable f → F (a • f) = a • F f) ∧
    (∀ f, countably_valued_measurable f → implies_of_pred (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ countably_valued_measurable f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := finite_strict_complete_distance.measure_extension_existence C
  choose u hu using fun f (hf : countably_valued_measurable f) => exists_sum_over_fintype C inter image hf
  let F : (X → K) → weighted_family M := fun f => if hf : countably_valued_measurable f then u f hf else 0
  have spec : ∀ {f}, countably_valued_measurable f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, countably_valued_measurable q → ⨆ k, implies_of_pred (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.image_measurable_set k)).trans (cell_fiber_decomposition.iSup_cell_fibers_eq_top C hq.image_measurable_set hq.homogeneous_independent_count_bound)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => cell_fiber_decomposition.cancel_mul_of_spanning_valuations (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have image_measurable_set := (hf.computable_pair_computable_function_closure_5_2 hg).image_measurable_set
    have fst := fun k => spec hf k.1 _ (image_measurable_set k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (image_measurable_set k) fun _ hx => congrArg Prod.snd hx
    refine ⟨cell_fiber_decomposition.cancel_mul_of_spanning_valuations (top (hf.computable_pair_computable_function_closure_5_2 hg)) fun k => ?_, cell_fiber_decomposition.cancel_mul_of_spanning_valuations (top (hf.computable_pair_computable_function_closure_5_2 hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (image_measurable_set k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (image_measurable_set k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.image_measurable_set k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.image_measurable_set k) fun _ hx => congrArg (a * ·) hx
  · have cells := cell_fiber_decomposition.cell_preimage_eq_iSup_fibers C hf.image_measurable_set hf.homogeneous_independent_count_bound {0}ᶜ
    rw [implies_of_pred, ← top hf, finite_strict_complete_distance.sub_map_iSup]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← support_mul_anti_mul, spec hf k _ (hf.image_measurable_set k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, support_eq_bot_iff_2]
    · rw [cell_fiber_decomposition.valuation_smul_eq_valuation hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), implies_of_pred, image _ (hf.image_measurable_set k)]
def simple_func_integral (f : X → K) : weighted_family M := (simple_func_integral_exists C).choose f
variable {C} {f g : X → K}
theorem simple_func_integral_one : simple_func_integral C 1 = 1 := (simple_func_integral_exists C).choose_spec.1
theorem simple_func_integral_mul (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) : simple_func_integral C (f * g) = simple_func_integral C f * simple_func_integral C g :=
  ((simple_func_integral_exists C).choose_spec.2.1 f g hf hg).1
theorem simple_func_integral_add (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) : simple_func_integral C (f + g) = simple_func_integral C f + simple_func_integral C g :=
  ((simple_func_integral_exists C).choose_spec.2.1 f g hf hg).2
theorem simple_func_integral_smul_module_map_teichmuller_2 (a : K) (hf : countably_valued_measurable f) : simple_func_integral C (a • f) = a • simple_func_integral C f := (simple_func_integral_exists C).choose_spec.2.2.1 a f hf
theorem simple_func_integral_support (hf : countably_valued_measurable f) : implies_of_pred (simple_func_integral C f) = C.cell {x | f x ≠ 0} := (simple_func_integral_exists C).choose_spec.2.2.2.1 f hf
private theorem simple_func_integral_non_simple (hf : ¬ countably_valued_measurable f) : simple_func_integral C f = 0 := (simple_func_integral_exists C).choose_spec.2.2.2.2 f hf
theorem simple_func_integral_measure_diff (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) : finite_strict_complete_distance.rank_in_subset (simple_func_integral C f - simple_func_integral C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : countably_valued_measurable (f - g) := hf.map₂ hg (· - ·)
  have sub : simple_func_integral C f - simple_func_integral C g = simple_func_integral C (f - g) := by rw [sub_eq_iff_eq_add, ← simple_func_integral_add simp hg, sub_add_cancel]
  rw [sub, ← support_eq_lifted_degree_bound, simple_func_integral_support simp, ← finite_strict_complete_distance.val_unfold, C.cell_measure_eq {x | (f - g) x ≠ 0} (simp.countably_valued_measurable_preimage {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

section proof_section
variable {E E' : Set X}
private theorem integral_indicator_mul (hE : MeasurableSet E) (h_k_exists_2 : MeasurableSet E') :
    simple_func_integral C (E.indicator (1 : X → K)) * simple_func_integral C (E'.indicator 1) = simple_func_integral C ((E ∩ E').indicator 1) := by
  rw [← simple_func_integral_mul (.admissible_indicator hE) (.admissible_indicator h_k_exists_2), Set.inter_indicator_one]
private theorem integral_indicator_idempotent (hE : MeasurableSet E) :
    simple_func_integral C (E.indicator (1 : X → K)) * simple_func_integral C (E.indicator 1) = simple_func_integral C (E.indicator 1) := by
  rw [integral_indicator_mul hE hE, Set.inter_self]
private theorem integral_indicator_complement (hE : MeasurableSet E) :
    1 - simple_func_integral C (E.indicator (1 : X → K)) = simple_func_integral C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← simple_func_integral_add (.admissible_indicator hE.compl) (.admissible_indicator hE), Set.indicator_compl_add_self, simple_func_integral_one]
private theorem cell_eq_integral_indicator (hE : MeasurableSet E) : implies_of_pred (simple_func_integral C (E.indicator (1 : X → K))) = C.cell E := by
  rw [simple_func_integral_support (.admissible_indicator hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem integral_mul_indicator_const (hf : countably_valued_measurable f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    simple_func_integral C f * simple_func_integral C (E.indicator 1) = k • simple_func_integral C (E.indicator 1) := by
  rw [← simple_func_integral_mul hf (.admissible_indicator hE), ← simple_func_integral_smul_module_map_teichmuller_2 k (.admissible_indicator hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem integral_fiberwise_cancellation {β : Type} {q : X → β} (hq : countably_valued_measurable q) {u v : weighted_family M}
    (h : ∀ k, u * simple_func_integral C ((q ⁻¹' {k}).indicator 1) = v * simple_func_integral C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  cell_fiber_decomposition.cancel_mul_of_spanning_valuations ((iSup_congr fun k => cell_eq_integral_indicator (hq.image_measurable_set k)).trans (cell_fiber_decomposition.iSup_cell_fibers_eq_top C hq.image_measurable_set hq.homogeneous_independent_count_bound)) h
end proof_section

private theorem integral_simple_approximation (hf : countably_valued_measurable f) : Tendsto (fun s : Finset K =>
    finite_strict_complete_distance.rank_in_subset (simple_func_integral C f - ∑ k ∈ s, k • simple_func_integral C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun s => ?_) (cell_fiber_decomposition.tendsto_cell_complement_fibers_zero C hf.image_measurable_set hf.homogeneous_independent_count_bound)
  have image_measurable_set := (hf.countably_valued_measurable_preimage (s : Set K)).compl
  have epsilon_index : simple_func_integral C f - ∑ k ∈ s, k • simple_func_integral C ((f ⁻¹' {k}).indicator 1) =
      simple_func_integral C f * simple_func_integral C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := integral_fiberwise_cancellation hf fun j => by
    have zero : simple_func_integral C ((∅ : Set X).indicator (1 : X → K)) = 0 := support_eq_bot_iff_2.1 ((cell_eq_integral_indicator .empty).trans C.cell_empty_eq_bot)
    have greedy_orthogonal_outside : ∀ k ≠ j, k • simple_func_integral C ((f ⁻¹' {k}).indicator 1) * simple_func_integral C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, integral_indicator_mul (hf.image_measurable_set k) (hf.image_measurable_set j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, integral_indicator_mul image_measurable_set (hf.image_measurable_set j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => greedy_orthogonal_outside k, smul_mul_assoc, integral_indicator_idempotent (hf.image_measurable_set j),
        integral_mul_indicator_const hf (hf.image_measurable_set j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => greedy_orthogonal_outside k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [epsilon_index, ← cell_eq_integral_indicator (K := K) image_measurable_set]
  exact (finite_strict_complete_distance.step_norm_mul_bound _ _).2
private theorem integral_fiberwise_bound (hf : countably_valued_measurable f) {S T : M.Sub Unit}
    (h : ∀ k, S.map_algEndo (simple_func_integral C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.map_algEndo (simple_func_integral C f) ≤ T :=
  cell_fiber_decomposition.norm_le_of_tendsto_approx (integral_simple_approximation hf) fun _ =>
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_finset_sum_le fun k _ => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_smul_le_submodule_lattice_operations_2 k _ S).trans (h k)
private theorem cell_iff_stab_indicator {S : M.Sub Unit} :
    C.is_orthogonal_at_level S ↔ ∀ E, MeasurableSet E → Stab (simple_func_integral C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← cell_eq_integral_indicator (K := K) hE, ← cell_eq_integral_indicator (K := K) hE.compl, ← integral_indicator_complement hE]
    exact (matroid_structure_entropy_decomposition_determinant_2.submodule_decompose_by_idempotent (integral_indicator_idempotent hE) S).symm
theorem cell_implies_stab_integral {S : M.Sub Unit} (hS : C.is_orthogonal_at_level S) (f : X → K) : Stab (simple_func_integral C f) S := by
  by_cases hf : countably_valued_measurable f
  · exact integral_fiberwise_bound hf fun k => cell_iff_stab_indicator.1 hS _ (hf.image_measurable_set k)
  · exact simple_func_integral_non_simple (C := C) hf ▸ Stab.zero_2 S
theorem stab_indicator_implies_cell {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (simple_func_integral C (E.indicator 1)) S) : C.is_orthogonal_at_level S :=
  cell_iff_stab_indicator.2 h
private theorem commute_cell_integral {φ : weighted_family M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (simple_func_integral C f) φ := by
  by_cases hf : countably_valued_measurable f
  · refine integral_fiberwise_cancellation (C := C) hf fun k => ?_
    have comm : Commute (simple_func_integral C ((f ⁻¹' {k}).indicator 1)) φ := cell_fiber_decomposition.stab_idempotent_commute (integral_indicator_idempotent (hf.image_measurable_set k))
      (by rw [cell_eq_integral_indicator (hf.image_measurable_set k)]; exact h _ (hf.image_measurable_set k))
      (by rw [integral_indicator_complement (hf.image_measurable_set k), cell_eq_integral_indicator (hf.image_measurable_set k).compl]; exact h _ (hf.image_measurable_set k).compl)
    have const := integral_mul_indicator_const (C := C) hf (hf.image_measurable_set k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact simple_func_integral_non_simple (C := C) hf ▸ Commute.zero_left _
private theorem alg_hom_integral_map (ψ : weighted_family M →ₐ[K] weighted_family M') {C' : measure_cell_structure Y (M'.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → implies_of_pred (ψ (simple_func_integral C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : countably_valued_measurable f) :
    ψ (simple_func_integral C f) = simple_func_integral C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (simple_func_integral C (E.indicator 1)) = simple_func_integral C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    matroid_structure_entropy_decomposition_determinant_2.idempotent_unique_by_ranges (by rw [← map_mul, integral_indicator_idempotent hE]) (integral_indicator_idempotent (hh hE)) ((cell E hE).trans (cell_eq_integral_indicator (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, integral_indicator_complement hE, map_one, integral_indicator_complement (hh hE)]
        exact (cell _ hE.compl).trans (cell_eq_integral_indicator (hh hE).compl).symm)
  refine integral_fiberwise_cancellation (C := C') (hf.comp hh) fun k => ?_
  rw [integral_mul_indicator_const (hf.comp hh) ((hf.comp hh).image_measurable_set k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.image_measurable_set k),
    ← map_mul, integral_mul_indicator_const hf (hf.image_measurable_set k) fun _ hx => hx, _root_.map_smul]
private theorem integral_eq_under_cell_map {C' : measure_cell_structure Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : countably_valued_measurable f) : simple_func_integral C f = simple_func_integral C' (f ∘ h) :=
  alg_hom_integral_map (AlgHom.id K _) hh (fun E hE => (cell_eq_integral_indicator hE).trans (cell E hE)) hf
theorem relation_extend_from_ring {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (image_measurable_set : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, good_shift_structure (simple_func_integral C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : good_shift_structure (simple_func_integral C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le image_measurable_set
  refine fun a => integral_fiberwise_bound ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine cell_fiber_decomposition.norm_le_of_tendsto_approx (squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [simple_func_integral_measure_diff (.admissible_indicator (le _ (hf' k))) (.admissible_indicator (image_measurable_set _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
end Cell

@[ext] structure filtration_pair (M : finite_strict_complete_distance.{0} K) where
  up : M.F
  eval_composed_with_w_nonzero : M.F
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair up eval_composed_with_w_nonzero

namespace filtration_pair
variable (n m : filtration_pair M)
def int_neg_primrec : filtration_pair M := ⟨n.eval_composed_with_w_nonzero, n.up, n.H_dominates_image.symm⟩
abbrev is_orthogonal_at_level (S : M.Sub Unit) : Prop := step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n.up n.eval_composed_with_w_nonzero S
abbrev good_matrix_predicate (x : M.F) : Prop := step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n.up n.eval_composed_with_w_nonzero x
theorem pairing_extension : ∃ C : measure_cell_structure ℝ (M.Sub Unit), C.ν = n.up.ad_equiv_t_scalar_action ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.eval_composed_with_w_nonzero.step a) ∧
    ∀ S, C.is_orthogonal_at_level S ↔ n.is_orthogonal_at_level S := by
  have comm : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun _ : Unit => n.up) fun _ => n.eval_composed_with_w_nonzero :=
    ⟨fun _ => n.H_dominates_image, fun _ _ => ⟨n.H_dominates_image.mirror_point_n, n.H_dominates_image.mirror_point_n_prime⟩⟩
  obtain ⟨C₀, coord, lift_preserves⟩ := comm.pairing_extension
  let C := C₀.reindex_T (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have eval_composed_with_w_nonzero : ∀ a, C.cell (Set.Iic (-a)) = n.eval_composed_with_w_nonzero.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => le_neg)).trans (coord () a).2
  refine ⟨C, (step_function_structure_entropy_decomposition_determinant.unique_by_step _ fun a => ?_).symm, fun a => ⟨up a, eval_composed_with_w_nonzero a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.cell_measure_eq _ measurableSet_Ici]
  · refine (n.H_dominates_image.stab_iff_stabilizes_all_pi S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← eval_composed_with_w_nonzero, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact cell_fiber_decomposition.cell_monotone_subset_cell_fiber_decomposition_2 C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact lift_preserves S (fun _ => h) _ (measurable_pi_apply () hE)
def canonical_chain : measure_cell_structure ℝ (M.Sub Unit) := n.pairing_extension.choose
private theorem canonical_chain_cell_Ici (a : ℝ) : n.canonical_chain.cell (Set.Ici a) = n.up.step a := (n.pairing_extension.choose_spec.2.1 a).1
private theorem canonical_chain_cell_Iic_neg (a : ℝ) : n.canonical_chain.cell (Set.Iic (-a)) = n.eval_composed_with_w_nonzero.step a :=
  (n.pairing_extension.choose_spec.2.1 a).2
private theorem canonical_chain_cell_Iic (a : ℝ) : n.canonical_chain.cell (Set.Iic a) = n.eval_composed_with_w_nonzero.step (-a) := by rw [← canonical_chain_cell_Iic_neg, neg_neg]
private theorem canonical_chain_sub_unit_iff {S : M.Sub Unit} : n.canonical_chain.is_orthogonal_at_level S ↔ n.is_orthogonal_at_level S := n.pairing_extension.choose_spec.2.2 S
private theorem canonical_chain_cell_unique {C : measure_cell_structure ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (eval_composed_with_w_nonzero : ∀ a, C.cell (Set.Iic a) = n.eval_composed_with_w_nonzero.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.canonical_chain.cell E = C.cell E :=
  cell_fiber_decomposition.cell_agrees_on_measurable_sets_cell_fiber_decomposition (fun a => (n.canonical_chain_cell_Ici a).trans (up a).symm) (fun a => (n.canonical_chain_cell_Iic a).trans (eval_composed_with_w_nonzero a).symm) hE
def fin_succ_is_type_fn (f : ℝ → K) : weighted_family M := simple_func_integral n.canonical_chain f
def commutes_with_all_tovs (φ : weighted_family M) : Prop := ∀ f, Commute (n.fin_succ_is_type_fn f) φ
def map {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (n : filtration_pair M) : filtration_pair M' :=
  ⟨map_field_element h n.up, map_field_element h n.eval_composed_with_w_nonzero, finite_strict_complete_distance.isometry_preserves_relation_iff _ _ n.H_dominates_image⟩
theorem map_commutes_with_tov {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (f : ℝ → K) :
    hom_induces_alg_endo_subalgebra_map Φ (n.fin_succ_is_type_fn f) = (n.map h).fin_succ_is_type_fn f := by
  by_cases hf : countably_valued_measurable f
  · refine alg_hom_integral_map (hom_induces_alg_endo_subalgebra_map Φ) measurable_id (fun E hE => ?_) hf
    rw [implies_of_pred, ← Φ.hom_map_top_hom_submodule_lattice_action_2, ← app_unit_commutes_with, ← implies_of_pred, cell_eq_integral_indicator hE]
    exact ((n.map h).canonical_chain_cell_unique (C := n.canonical_chain.Tag_map_monotone (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.canonical_chain_cell_Ici a)) (fun a => congrArg (Φ.app Unit) (n.canonical_chain_cell_Iic a)) hE).symm
  · rw [fin_succ_is_type_fn, fin_succ_is_type_fn, simple_func_integral_non_simple hf, simple_func_integral_non_simple hf, map_zero]
theorem swap_tov_reflects_argument (f : ℝ → K) : n.int_neg_primrec.fin_succ_is_type_fn f = n.fin_succ_is_type_fn fun a => f (-a) := by
  by_cases hf : countably_valued_measurable f
  · refine integral_eq_under_cell_map measurable_neg (fun E hE => n.int_neg_primrec.canonical_chain_cell_unique (C := n.canonical_chain.reindex_T _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.canonical_chain.cell (Set.ext fun b => le_neg)).trans (n.canonical_chain_cell_Iic_neg a)
    · exact (congrArg n.canonical_chain.cell (Set.ext fun b => neg_le)).trans (n.canonical_chain_cell_Ici (-a))
  · have hf' : ¬ countably_valued_measurable fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [fin_succ_is_type_fn, fin_succ_is_type_fn, simple_func_integral_non_simple hf, simple_func_integral_non_simple hf']
theorem indicator_Ici_gives_up_step (a : ℝ) : implies_of_pred (n.fin_succ_is_type_fn ((Set.Ici a).indicator 1)) = n.up.step a :=
  (cell_eq_integral_indicator measurableSet_Ici).trans (n.canonical_chain_cell_Ici a)
theorem indicator_Iic_eq_step (a : ℝ) : implies_of_pred (n.fin_succ_is_type_fn ((Set.Iic (-a)).indicator 1)) = n.eval_composed_with_w_nonzero.step a :=
  (cell_eq_integral_indicator measurableSet_Iic).trans (n.canonical_chain_cell_Iic_neg a)
variable {n m}
theorem stab_lift {S : M.Sub Unit} (h : n.is_orthogonal_at_level S) (f : ℝ → K) : Stab (n.fin_succ_is_type_fn f) S :=
  cell_implies_stab_integral (n.canonical_chain_sub_unit_iff.2 h) f
theorem mem_iff_stab_up_and_down_steps {φ : weighted_family M} : n.commutes_with_all_tovs φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.eval_composed_with_w_nonzero.step a) :=
  ⟨fun h => ⟨fun a => n.indicator_Ici_gives_up_step a ▸ cell_fiber_decomposition.stab_of_commute_element (h _),
      fun a => n.indicator_Iic_eq_step a ▸ cell_fiber_decomposition.stab_of_commute_element (h _)⟩,
    fun h => commute_cell_integral fun _ => cell_fiber_decomposition.stab_of_cell_measurable_set n.canonical_chain (fun a => (n.canonical_chain_cell_Ici a).symm ▸ h.1 a)
      fun a => (n.canonical_chain_cell_Iic a).symm ▸ h.2 (-a)⟩
theorem mem_of_stab_up_down_and_function (h : n.good_matrix_predicate m.up) (h' : n.good_matrix_predicate m.eval_composed_with_w_nonzero) (f : ℝ → K) : n.commutes_with_all_tovs (m.fin_succ_is_type_fn f) := by
  obtain ⟨up, eval_composed_with_w_nonzero⟩ := m.H_dominates_image.relation_symmetry_transfer n.H_dominates_image h h'
  exact mem_iff_stab_up_and_down_steps.2 ⟨fun a => stab_lift (up a) f, fun a => stab_lift (eval_composed_with_w_nonzero a) f⟩
theorem commutes_with_all_tovs.mul {φ ψ : weighted_family M} (h : n.commutes_with_all_tovs φ) (h' : n.commutes_with_all_tovs ψ) : n.commutes_with_all_tovs (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem commutes_with_all_tovs.inv_2 {u : (weighted_family M)ˣ} (h : n.commutes_with_all_tovs u.1) : n.commutes_with_all_tovs u⁻¹.1 := fun f => (h f).units_inv_right
theorem commutes_with_all_tovs.mem_map_sub {φ : weighted_family M} (h : n.commutes_with_all_tovs φ) {S : M.Sub Unit} (hS : n.is_orthogonal_at_level S) : n.is_orthogonal_at_level (S.map_algEndo φ) := by
  refine n.canonical_chain_sub_unit_iff.1 (stab_indicator_implies_cell fun E _ => ?_)
  rw [Stab, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul, ← fin_succ_is_type_fn, (h _).eq, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le φ (stab_lift hS _)
theorem commutes_with_all_tovs.lift_preserves {u : (weighted_family M)ˣ} (h : n.commutes_with_all_tovs u.1) {x : M.F} (hx : n.good_matrix_predicate x) : n.good_matrix_predicate (units_to_order_iso u • x) :=
  fun a => h.mem_map_sub (hx a)
theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.smul_eq_self_of_stab_all_steps {u : (weighted_family M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : units_to_order_iso u • x = x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 (h a) (unit_cardinality_invariance u _).ge)

variable (n)
def _root_.entropy_decomposition_determinant.module_map_teichmuller.floor_scaled_power_filtration_pair_tov_chain (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem floor_scaled_power_witness (p D : ℕ) : countably_valued_measurable (floor_scaled_power_filtration_pair_tov_chain p D) := .simple_func_int_valued (measurable_id.mul_const _).floor
theorem tor_mul (p D : ℕ) (s t : Kˣ) : (n.fin_succ_is_type_fn fun a => ((s * t : Kˣ) : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a) =
    (n.fin_succ_is_type_fn fun a => (s : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a) * n.fin_succ_is_type_fn fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a := by
  rw [fin_succ_is_type_fn, fin_succ_is_type_fn, fin_succ_is_type_fn, ← simple_func_integral_mul ((floor_scaled_power_witness p D).map ((s : K) ^ ·)) ((floor_scaled_power_witness p D).map ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem tor_one (p D : ℕ) : (n.fin_succ_is_type_fn fun a => ((1 : Kˣ) : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a) = 1 :=
  (congrArg n.fin_succ_is_type_fn (funext fun _ => one_zpow _)).trans simple_func_integral_one
def tor (p D : ℕ) : Kˣ →* (weighted_family M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.fin_succ_is_type_fn fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a
    map_one' := n.tor_one p D
    map_mul' := n.tor_mul p D }
theorem tor_coe (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.fin_succ_is_type_fn fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a := rfl
def probability_x (p D : ℕ) (i : ℤ) : weighted_family M := n.fin_succ_is_type_fn ({a | floor_scaled_power_filtration_pair_tov_chain p D a = i}.indicator 1)
private theorem preimage_of_upper_set_under_scaling {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, floor_scaled_power_filtration_pair_tov_chain, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem eval_indicator_of_pi (p D : ℕ) (i : ℤ) : implies_of_pred (n.probability_x p D i) = n.canonical_chain.cell (floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' {i}) :=
  cell_eq_integral_indicator ((floor_scaled_power_witness p D).image_measurable_set i)
private theorem summable_weighted_valuation {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * finite_strict_complete_distance.r_log_bound (implies_of_pred (n.probability_x p D i)) := by
  refine (n.up.summable_step_differences (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' {i} = floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' Set.Ici i \ floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have image_measurable_set := (floor_scaled_power_witness p D).countably_valued_measurable_preimage
  rw [eval_indicator_of_pi, ← finite_strict_complete_distance.val_unfold, n.canonical_chain.cell_measure_eq _ (image_measurable_set _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (image_measurable_set _),
    ← n.canonical_chain.cell_measure_eq _ (image_measurable_set _), ← n.canonical_chain.cell_measure_eq _ (image_measurable_set _), preimage_of_upper_set_under_scaling hp, preimage_of_upper_set_under_scaling hp,
    canonical_chain_cell_Ici, canonical_chain_cell_Ici, div_eq_mul_inv, div_eq_mul_inv]
theorem filtration_from_filtration_pair {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : orthogonal_decomposition_probabilistic_independence_bounds M, (∀ i, G.π i = n.probability_x p D i) ∧
    (∀ φ : ℤ → K, G.fin_succ_is_type_fn φ = n.fin_succ_is_type_fn fun a => φ (floor_scaled_power_filtration_pair_tov_chain p D a)) ∧ (∀ i : ℤ, G.upper_tail_sup i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.B_lt_C i = ⨆ b > -(i / (p : ℝ) ^ D), n.eval_composed_with_w_nonzero.step b := by
  have simp := floor_scaled_power_witness p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, implies_of_pred (n.probability_x p D l) = n.canonical_chain.cell (floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' T) := fun T => by
    simp only [eval_indicator_of_pi]
    exact (cell_fiber_decomposition.cell_preimage_eq_iSup_fibers n.canonical_chain simp.image_measurable_set simp.homogeneous_independent_count_bound T).symm
  let G : orthogonal_decomposition_probabilistic_independence_bounds M :=
    { π := n.probability_x p D
      idem i := integral_indicator_idempotent (simp.image_measurable_set i)
      greedy_orthogonal_outside i j hij := support_eq_bot_iff_2.1 <| (congrArg implies_of_pred (integral_indicator_mul (simp.image_measurable_set i) (simp.image_measurable_set j))).trans <| by
        rw [cell_eq_integral_indicator ((simp.image_measurable_set i).inter (simp.image_measurable_set j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.canonical_chain.cell_empty_eq_bot]
      total := (iSup_congr (n.eval_indicator_of_pi p D)).trans (cell_fiber_decomposition.iSup_cell_fibers_eq_top n.canonical_chain simp.image_measurable_set simp.homogeneous_independent_count_bound)
      sq := n.summable_weighted_valuation hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.right_cancellation_2 fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.lift_right_action]
    exact (integral_mul_indicator_const (simp.map φ) (simp.image_measurable_set i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [preimage_of_upper_set_under_scaling hp, canonical_chain_cell_Ici])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, preimage_of_upper_set_under_scaling hp, Set.compl_Ici, cell_fiber_decomposition.cell_Iio_as_iSup_Iic]
    simp only [canonical_chain_cell_Iic_neg]
theorem torus_map_commutes_with_homomorphism {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.map_commutes_with_tov h _)
end filtration_pair

structure measurable_sq_integrable (C : measure_cell_structure X (M.Sub Unit)) (h : X → ℝ) : Prop where
  image_measurable_set : Measurable h
  mem : MemLp h 2 C.ν
def element_from_sq_integrable {C : measure_cell_structure X (M.Sub Unit)} {h : X → ℝ} (hh : measurable_sq_integrable C h) : filtration_pair M :=
  ⟨C.tag_of (hh.mem.toLp h), C.tag_of (-hh.mem.toLp h), C.embedding_negation_property _⟩
section
variable {C : measure_cell_structure X (M.Sub Unit)} {h : X → ℝ} (hh : measurable_sq_integrable C h)
private theorem upper_step_is_cell_of_superlevel_set (a : ℝ) : (element_from_sq_integrable hh).up.step a = C.cell {x | a ≤ h x} :=
  C.to_stepFunction_ae_eq _ hh.image_measurable_set hh.mem.coeFn_toLp a
private theorem lower_step_is_cell_of_neg_superlevel_set (a : ℝ) : (element_from_sq_integrable hh).eval_composed_with_w_nonzero.step a = C.cell {x | a ≤ -h x} :=
  C.to_stepFunction_ae_eq _ hh.image_measurable_set.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem evaluation_via_composition {f : ℝ → K} (hf : countably_valued_measurable f) : (element_from_sq_integrable hh).fin_succ_is_type_fn f = simple_func_integral C (f ∘ h) :=
  integral_eq_under_cell_map hh.image_measurable_set (fun _ => (element_from_sq_integrable hh).canonical_chain_cell_unique (C := C.reindex_T h hh.image_measurable_set) (fun a => (upper_step_is_cell_of_superlevel_set hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (lower_step_is_cell_of_neg_superlevel_set hh (-a)).symm) hf
theorem uniqueness_from_step_data {n : filtration_pair M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.eval_composed_with_w_nonzero.step a) : element_from_sq_integrable hh = n :=
  filtration_pair.ext (step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (upper_step_is_cell_of_superlevel_set hh a).trans (h₁ a)))
    (step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (lower_step_is_cell_of_neg_superlevel_set hh a).trans (h₂ a)))
end

end entropy_decomposition_determinant.module_map_teichmuller
