module

public import Proofs.step_function_symmetry
public import Proofs.cell_decomposition_lp_embedding
import Proofs.measurable_fiber_decomposition
import Proofs.lattice_valuation_summable
import Proofs.sub_unit_predicate_lattice

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K} {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y]

structure countably_valued_measurable {β : Type} (f : X → β) : Prop where
  measurable_coe_x : ∀ k, MeasurableSet (f ⁻¹' {k})
  min_as_double_indicator_sum : (Set.range f).Countable
namespace countably_valued_measurable
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem measurable_preimage (hf : countably_valued_measurable f) (T : Set β) : MeasurableSet (f ⁻¹' T) := by
  exact cell_fiber_decomposition.measurable_preimage_countable_range_cell_fiber_decomposition_3 hf.measurable_coe_x hf.min_as_double_indicator_sum T
theorem const (k : β) : countably_valued_measurable fun _ : X => k := by
  exact ⟨fun k' => by by_cases h : k = k' <;> simp [Set.preimage, h],
    (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : countably_valued_measurable f) {h : Y → X} (hh : Measurable h) : countably_valued_measurable (f ∘ h) := by
  exact ⟨fun k => hh (hf.measurable_coe_x k), hf.min_as_double_indicator_sum.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : countably_valued_measurable f) (φ : β → γ) : countably_valued_measurable fun x => φ (f x) := by
  exact ⟨fun k => hf.measurable_preimage (φ ⁻¹' {k}), (hf.min_as_double_indicator_sum.image φ).mono (Set.range_comp φ f).le⟩
private theorem shifted_pair (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) : countably_valued_measurable fun x => (f x, g x) := by
  refine ⟨fun k => ?_, (hf.min_as_double_indicator_sum.prod hg.min_as_double_indicator_sum).mono (Set.range_pair_subset f g)⟩
  rw [← Prod.mk.eta (p := k), ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  exact (hf.measurable_coe_x _).inter (hg.measurable_coe_x _)
private theorem of_equality {g : X → β} (hf : countably_valued_measurable f) (h : f = g) : countably_valued_measurable g := h ▸ hf
theorem map₂ (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) (φ : β → γ → δ) : countably_valued_measurable fun x => φ (f x) (g x) := by
  exact (hf.shifted_pair hg).map fun p => φ p.1 p.2
theorem measurable_int_valued {h : X → ℤ} (hh : Measurable h) : countably_valued_measurable h := by
  exact ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem pred_dom_indicator {E : Set X} (hE : MeasurableSet E) : countably_valued_measurable (E.indicator (1 : X → K)) := by
  exact ((measurable_int_valued (measurable_one.indicator hE)).map (Int.cast : ℤ → K)).of_equality
    (funext fun x => by by_cases hx : x ∈ E <;> simp [hx])
end countably_valued_measurable

section Cell
variable (C : measure_cell_structure X (M.Sub Unit))
private theorem phi_limit_full {e : Set X → weighted_family M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → sub_of_unit (e E) = C.cell E) {f : X → K} (hf : countably_valued_measurable f) :
    ∃ u : weighted_family M, (∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E) ∧
      Tendsto (fun s : Finset K => finite_strict_complete_distance.rank_in_subset (∑ k ∈ s, k • e (f ⁻¹' {k}) - u)) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := finite_strict_complete_distance.summable_family_convergence (fun k => k • e (f ⁻¹' {k}))
    ((cell_fiber_decomposition.summable_fiber_measures C.ν hf.measurable_coe_x).of_nonneg_of_le (fun _ => finite_strict_complete_distance.step_norm_nonneg _) fun k =>
      (finite_strict_complete_distance.rank_monotone_in_naturals (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_smul_le_submodule_lattice_operations_2 k _ ⊤)).trans_eq
        ((congrArg finite_strict_complete_distance.is_pow_of_succ (image _ (hf.measurable_coe_x k))).trans (C.cell_measure_eq _ (hf.measurable_coe_x k))))
  refine ⟨u, fun k E hE hk => sub_eq_zero.1 (norm_zero_of_tendsto_zero_bound hu ((eventually_ge_atTop {k}).mono
      fun s hs => ?_)),
    hu⟩
  have fib : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (hs (Finset.mem_singleton_self k)) fun j _
        hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.measurable_coe_x k) hE, (Set.inter_eq_right (s := f ⁻¹' {k})).2 hk]
    rw [smul_mul_assoc, ← inter _ _ (hf.measurable_coe_x j) hE, Set.eq_empty_of_forall_notMem (s := f ⁻¹' {j}
        ∩ E) fun x hx =>
      hj ((show f x = j from hx.1).symm.trans (hk x hx.2)), support_eq_bot_iff_x.1 ((image ∅ .empty).trans
          C.cell_empty_is_bot),
      _root_.smul_zero]
  rw [← fib, ← sub_mul]
  exact (finite_strict_complete_distance.seminorm_submultiplicative _ _).1.trans (le_of_eq (by rw [← neg_sub, finite_strict_complete_distance.seminorm_negation_invariance]))
theorem integral_exists_multiplicative : ∃ F : (X → K) → weighted_family M, F 1 = 1 ∧
    (∀ f g, countably_valued_measurable f → countably_valued_measurable g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, countably_valued_measurable f → F (a • f) = a • F f) ∧
    (∀ f, countably_valued_measurable f → sub_of_unit (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ countably_valued_measurable f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := finite_strict_complete_distance.exists_multiplicative_additive_measure_from_cell C
  let F : (X → K) → weighted_family M := fun f => if hf : countably_valued_measurable f then (phi_limit_full C inter image hf).choose
      else 0
  have sp : ∀ {β : Type} {q : X → β} (hq : countably_valued_measurable q) (φ : β → K) b,
      F (fun x => φ (q x)) * e (q ⁻¹' {b}) = φ b • e (q ⁻¹' {b}) := @fun _ q hq φ b => by
    simp only [F, dif_pos (hq.map φ)]
    exact (phi_limit_full C inter image (hq.map φ)).choose_spec.1 _ _ (hq.measurable_coe_x b) fun x hx => congrArg
        φ (show q x = b from hx)
  have top : ∀ {β : Type} {q : X → β}, countably_valued_measurable q → ⨆ k, sub_of_unit (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.measurable_coe_x k)).trans (cell_fiber_decomposition.iSup_cell_fibers_eq_top C hq.measurable_coe_x hq.min_as_double_indicator_sum)
  refine ⟨F, by simpa [univ, Pi.one_def] using sp (countably_valued_measurable.const (X := X) ()) (fun _ => (1 : K)) (),
    fun f g hf hg => ⟨cell_fiber_decomposition.cancellation_via_dense_family (top (hf.shifted_pair hg)) fun k => ?_,
        cell_fiber_decomposition.cancellation_via_dense_family (top (hf.shifted_pair hg)) fun k => ?_⟩,
    fun a f hf => cell_fiber_decomposition.cancellation_via_dense_family (top hf) fun k => ?_, fun f hf => ?_, fun f hf =>
        dif_neg hf⟩
  · erw [sp (hf.shifted_pair hg) fun p => p.1 * p.2, mul_assoc, sp (hf.shifted_pair hg) Prod.snd, mul_smul_comm,
      sp (hf.shifted_pair hg) Prod.fst, smul_smul, mul_comm k.2]
  · erw [sp (hf.shifted_pair hg) fun p => p.1 + p.2, add_mul, sp (hf.shifted_pair hg) Prod.fst, sp (hf.shifted_pair hg)
      Prod.snd, add_smul]
  · erw [sp hf (a • ·), smul_mul_assoc, sp hf fun c => c, smul_smul, smul_eq_mul]
  have hN := (hf.measurable_coe_x 0).compl
  have cut : ∀ k, e (f ⁻¹' {0})ᶜ * e (f ⁻¹' {k}) = if k = 0 then 0 else e (f ⁻¹' {k}) := fun k => by
    rw [← inter _ _ hN (hf.measurable_coe_x k)]
    split_ifs with h
    · rw [h, Set.compl_inter_self]
      exact support_eq_bot_iff_x.1 ((image _ .empty).trans C.cell_empty_is_bot)
    · rw [Set.inter_eq_right.2 ((Set.disjoint_singleton.2 h).preimage f).subset_compl_right]
  have s := sp hf fun c => c
  have h1 : F f = e (f ⁻¹' {0})ᶜ * F f := cell_fiber_decomposition.cancellation_via_dense_family (top hf) fun k => by
    rw [s, mul_assoc, s, mul_smul_comm, cut]
    split_ifs with h <;> simp [h]
  have h2 : e (f ⁻¹' {0})ᶜ = F f * F fun x => (f x)⁻¹ := cell_fiber_decomposition.cancellation_via_dense_family (top hf) fun k
      => by
    rw [cut, mul_assoc, sp hf fun c => c⁻¹, mul_smul_comm, s, smul_smul]
    split_ifs with h <;> simp [h]
  exact le_antisymm (h1 ▸ (support_mul_le_left _ _).trans (image _ hN).le) ((image _ hN).ge.trans (h2 ▸
      support_mul_le_left _ _))
def simple_func_integral (f : X → K) : weighted_family M := (integral_exists_multiplicative C).choose f
variable {C} {f g : X → K}
theorem integral_one_module_map_teichmuller : simple_func_integral C 1 = 1 := by
  exact (integral_exists_multiplicative C).choose_spec.1
theorem integral_mul_module_map_teichmuller (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) : simple_func_integral C (f * g) = simple_func_integral C f * simple_func_integral C g := by
  exact ((integral_exists_multiplicative C).choose_spec.2.1 f g hf hg).1
theorem integral_add_module_map_teichmuller (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) : simple_func_integral C (f + g) = simple_func_integral C f + simple_func_integral C g := by
  exact ((integral_exists_multiplicative C).choose_spec.2.1 f g hf hg).2
theorem simple_func_integral_smul_module_map_teichmuller_3 (a : K) (hf : countably_valued_measurable f) : simple_func_integral C (a • f) = a • simple_func_integral C f := by
  exact (integral_exists_multiplicative C).choose_spec.2.2.1 a f hf
theorem simple_func_integral_cell_decomposition (hf : countably_valued_measurable f) : sub_of_unit (simple_func_integral C f) = C.cell {x | f x ≠ 0} := by
  exact (integral_exists_multiplicative C).choose_spec.2.2.2.1 f hf
private theorem simple_func_integral_zero_of_not_simple (hf : ¬ countably_valued_measurable f) : simple_func_integral C f = 0 := by
  exact (integral_exists_multiplicative C).choose_spec.2.2.2.2 f hf
private theorem cell_determines_idempotent {p q : weighted_family M} (hq : q * q = q) (h₁ : sub_of_unit p = sub_of_unit q) (h₂ : sub_of_unit (1 - p) = sub_of_unit (1
    - q)) :
    p = q := by
  have a := (support_le_idempotent_iff hq).1 h₁.le
  have b := (support_le_idempotent_iff (IsIdempotentElem.one_sub hq)).1 h₂.le
  rw [sub_mul, one_mul, mul_sub, mul_one, a] at b
  exact (sub_eq_zero.1 (sub_eq_self.1 b)).symm
theorem simple_func_integral_difference_real_measure (hf : countably_valued_measurable f) (hg : countably_valued_measurable g) : finite_strict_complete_distance.rank_in_subset (simple_func_integral C f - simple_func_integral C g) = C.ν.real {x | f
    x ≠ g x} := by
  have hfg : countably_valued_measurable (f - g) := (hf.map₂ hg (· - ·)).of_equality rfl
  rw [show simple_func_integral C f - simple_func_integral C g = simple_func_integral C (f - g) by rw [sub_eq_iff_eq_add, ← integral_add_module_map_teichmuller hfg hg,
                                                                                                    sub_add_cancel], ← norm_eval_eq_apply,
    simple_func_integral_cell_decomposition hfg, ← finite_strict_complete_distance.val_unfold, C.cell_measure_eq {x | (f - g) x ≠ 0} (hfg.measurable_preimage {0}ᶜ)]
  simp [sub_eq_zero]
section proof_section
variable {E E' : Set X}
private theorem integral_indicator_mul (hE : MeasurableSet E) (h_k_exists_2 : MeasurableSet E') :
    simple_func_integral C (E.indicator (1 : X → K)) * simple_func_integral C (E'.indicator 1) = simple_func_integral C ((E ∩ E').indicator 1) := by
  rw [← integral_mul_module_map_teichmuller (.pred_dom_indicator hE) (.pred_dom_indicator h_k_exists_2), Set.inter_indicator_one]
private theorem integral_indicator_idempotent (hE : MeasurableSet E) :
    simple_func_integral C (E.indicator (1 : X → K)) * simple_func_integral C (E.indicator 1) = simple_func_integral C (E.indicator 1) := by
  rw [integral_indicator_mul hE hE, Set.inter_self]
private theorem complement_indicator_integral (hE : MeasurableSet E) :
    1 - simple_func_integral C (E.indicator (1 : X → K)) = simple_func_integral C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← integral_add_module_map_teichmuller (.pred_dom_indicator hE.compl) (.pred_dom_indicator hE),
      Set.indicator_compl_add_self, integral_one_module_map_teichmuller]
private theorem indicator_integral_cell (hE : MeasurableSet E) : sub_of_unit (simple_func_integral C (E.indicator (1 : X → K))) = C.cell E
    := by
  rw [simple_func_integral_cell_decomposition (.pred_dom_indicator hE)]
  congr 1; ext x
  by_cases hx : x ∈ E <;> simp [hx]
private theorem simple_func_integral_mul_indicator_on_set (hf : countably_valued_measurable f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    simple_func_integral C f * simple_func_integral C (E.indicator 1) = k • simple_func_integral C (E.indicator 1) := by
  rw [← integral_mul_module_map_teichmuller hf (.pred_dom_indicator hE), ← simple_func_integral_smul_module_map_teichmuller_3 _ (.pred_dom_indicator hE)]
  congr 1; funext x
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem simple_func_integral_injective {β : Type} {q : X → β} (hq : countably_valued_measurable q) {u v : weighted_family M}
    (h : ∀ k, u * simple_func_integral C ((q ⁻¹' {k}).indicator 1) = v * simple_func_integral C ((q ⁻¹' {k}).indicator 1)) : u = v
        := by
  exact cell_fiber_decomposition.cancellation_via_dense_family ((iSup_congr fun k => indicator_integral_cell (hq.measurable_coe_x k)).trans
    (cell_fiber_decomposition.iSup_cell_fibers_eq_top C hq.measurable_coe_x hq.min_as_double_indicator_sum)) h
end proof_section

private theorem simple_func_integral_span_bound (hf : countably_valued_measurable f) {S T : M.Sub Unit}
    (h : ∀ k, S.sub_map_by_endomorphism (simple_func_integral C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.sub_map_by_endomorphism (simple_func_integral C f) ≤ T := by
  obtain ⟨u, hu, lim⟩ := phi_limit_full C (fun E F hE hF => (integral_indicator_mul hE hF).symm) (fun _ h => indicator_integral_cell
      h) hf
  obtain rfl : u = simple_func_integral C f := simple_func_integral_injective hf fun k => by
    rw [hu k _ (hf.measurable_coe_x k) fun _ => id, simple_func_integral_mul_indicator_on_set hf (hf.measurable_coe_x k) fun _ => id]
  exact cell_fiber_decomposition.stab_closed_under_limit (lim.congr fun s => by rw [← finite_strict_complete_distance.seminorm_negation_invariance, neg_sub]) fun s =>
    matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_finset_sum_le fun k _ => (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_smul_le_submodule_lattice_operations_2 k _ S).trans (h k)
private theorem stab_indicator_iff_cell_stab {S : M.Sub Unit} :
    C.is_orthogonal_at_level S ↔ ∀ E, MeasurableSet E → Stab (simple_func_integral C (E.indicator 1)) S := by
  obtain ⟨e, univ, -, union, image, transitive_via⟩ := finite_strict_complete_distance.exists_multiplicative_additive_measure_from_cell C
  rw [transitive_via S]
  refine forall₂_congr fun E hE => iff_of_eq (congrArg (fun φ => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism φ S ≤ S) (cell_determines_idempotent
      (integral_indicator_idempotent hE) ?_ ?_))
  · rw [indicator_integral_cell hE]
    exact image E hE
  · rw [complement_indicator_integral hE, indicator_integral_cell hE.compl, ← univ, ← Set.union_compl_self E, union _ _ hE hE.compl
      disjoint_compl_right,
      add_sub_cancel_left]
    exact image _ hE.compl
theorem stab_cell_implies_stab_simple_func {S : M.Sub Unit} (hS : C.is_orthogonal_at_level S) (f : X → K) : Stab (simple_func_integral C f) S := by
  by_cases hf : countably_valued_measurable f
  · exact simple_func_integral_span_bound hf fun k => stab_indicator_iff_cell_stab.1 hS _ (hf.measurable_coe_x k)
  · exact simple_func_integral_zero_of_not_simple hf ▸ Stab.zero_2 S
theorem stab_indicator_implies_stab_cell {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (simple_func_integral C (E.indicator 1))
    S) : C.is_orthogonal_at_level S := by
  exact stab_indicator_iff_cell_stab.2 h
private theorem cell_stab_implies_commute {φ : weighted_family M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (simple_func_integral C f) φ := by
  by_cases hf : countably_valued_measurable f
  · refine simple_func_integral_injective (C := C) hf fun k => ?_
    have hk := hf.measurable_coe_x k
    have c : Commute (simple_func_integral C ((f ⁻¹' {k}).indicator 1)) φ := cell_fiber_decomposition.commute_from_idempotent_stab
        (integral_indicator_idempotent hk)
      (by rw [indicator_integral_cell hk]; exact h _ hk) (by rw [complement_indicator_integral hk, indicator_integral_cell hk.compl]; exact h _
                                                              hk.compl)
    rw [mul_assoc, ← c.eq, ← mul_assoc, simple_func_integral_mul_indicator_on_set hf hk fun _ => id, mul_assoc φ,
      simple_func_integral_mul_indicator_on_set hf hk fun _ => id, smul_mul_assoc, mul_smul_comm, c.eq]
  · exact simple_func_integral_zero_of_not_simple hf ▸ Commute.zero_left φ
private theorem alg_hom_map_simple_func_integral (ψ : weighted_family M →ₐ[K] weighted_family M') {C' : measure_cell_structure Y (M'.Sub Unit)} {h : Y → X} (hh :
    Measurable h)
    (cell : ∀ E, MeasurableSet E → sub_of_unit (ψ (simple_func_integral C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf :
        countably_valued_measurable f) :
    ψ (simple_func_integral C f) = simple_func_integral C' (f ∘ h) := by
  have ind : ∀ E, MeasurableSet E → ψ (simple_func_integral C (E.indicator 1)) = simple_func_integral C' ((h ⁻¹' E).indicator 1) :=
      fun E hE =>
    cell_determines_idempotent (integral_indicator_idempotent (hh hE)) (by rw [cell E hE, indicator_integral_cell (hh hE)]) (by
      rw [complement_indicator_integral (hh hE), indicator_integral_cell (hh hE).compl, ← Set.preimage_compl, ← cell _ hE.compl, ←
          complement_indicator_integral hE,
        map_sub, map_one])
  refine simple_func_integral_injective (C := C') (hf.comp hh) fun k => ?_
  erw [← ind _ (hf.measurable_coe_x k)]
  rw [← map_mul,
    simple_func_integral_mul_indicator_on_set hf (hf.measurable_coe_x k) fun _ => id, map_smul, ind _ (hf.measurable_coe_x k),
    simple_func_integral_mul_indicator_on_set (hf.comp hh) (hh (hf.measurable_coe_x k)) fun _ => id]
theorem approximation_by_set_ring {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (measurable_coe_x : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, rmk_exp_scaling (simple_func_integral C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : rmk_exp_scaling (simple_func_integral C f) x y c := by
  have hle := MeasurableSpace.generateFrom_le measurable_coe_x
  refine fun a => simple_func_integral_span_bound ⟨fun k => hle _ (hf' k), hf⟩ fun k => ?_
  choose A hA lt using fun n : ℕ => exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα :=
      .generateFrom 𝒜)
    (μ := C.ν.trim hle) ring ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2
        univ, by simp⟩ rfl
    (hf' k) (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n)))
  refine cell_fiber_decomposition.stab_closed_under_limit (squeeze_zero
    (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat) fun n => h
        _ (hA n) a
  rw [simple_func_integral_difference_real_measure (.pred_dom_indicator (hle _ (hf' k))) (.pred_dom_indicator (measurable_coe_x _ (hA n)))]
  refine (measureReal_mono (μ := C.ν) (show _ ⊆ symmDiff (A n) _ from fun z hz => ?_)).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((trim_measurableSet_eq hle
      ((MeasurableSpace.measurableSet_generateFrom (hA n)).symmDiff (hf' k))).symm.trans_lt (lt
          n)).le)
  by_cases h1 : z ∈ f ⁻¹' {k} <;> by_cases h2 : z ∈ A n <;> simp [Set.mem_symmDiff, h1, h2] at hz ⊢
end Cell

@[ext] structure filtration_pair (M : finite_strict_complete_distance.{0} K) where
  up : M.F
  eval_composed_with_w_nonzero : M.F
  top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair up eval_composed_with_w_nonzero

namespace filtration_pair
variable (n m : filtration_pair M)
def tag_negate : filtration_pair M := ⟨n.eval_composed_with_w_nonzero, n.up, n.top_relation.symm⟩
abbrev is_orthogonal_at_level (S : M.Sub Unit) : Prop := step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n.up n.eval_composed_with_w_nonzero S
abbrev good_matrix_predicate (x : M.F) : Prop := step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n.up n.eval_composed_with_w_nonzero x
theorem exists_step_function_coupling : ∃ C : measure_cell_structure ℝ (M.Sub Unit), C.ν = n.up.pushforward_measure ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.eval_composed_with_w_nonzero.step a) ∧
    ∀ S, C.is_orthogonal_at_level S ↔ n.is_orthogonal_at_level S := by
  have comm : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun _ : Unit => n.up) fun _ => n.eval_composed_with_w_nonzero :=
    ⟨fun _ => n.top_relation, fun _ _ => ⟨n.top_relation.mirror_point_n, n.top_relation.between_self⟩⟩
  obtain ⟨C₀, cell, transitive_via⟩ := comm.exists_step_function_coupling
  let C := C₀.preimage_2 (fun p => p ()) (measurable_pi_apply ())
  have law : C.ν = n.up.pushforward_measure :=
    (step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness n.up fun a => by rw [← (cell () a).1]; exact (C.cell_measure_eq _
                                                                                                             measurableSet_Ici).symm).symm
  have mem : MemLp (fun a : ℝ => a) 2 C.ν := by rw [law]; exact step_function_structure_entropy_decomposition_determinant.identity_memLp_two n.up
  refine ⟨C, law, fun a => ⟨(cell () a).1, (congrArg C₀.cell (Set.ext fun _ => le_neg.symm)).trans
      (cell () a).2⟩,
    fun S => ⟨fun h => ?_, fun h E hE => transitive_via S (fun _ => h) _ (measurable_pi_apply () hE)⟩⟩
  have k := (C.equality_characterization S).1 h (mem.toLp _)
  rwa [step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (C.step_function_eq_cell_ae _ measurable_id mem.coeFn_toLp a).trans (cell () a).1),
    step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (C.step_function_eq_cell_ae _ measurable_id.neg ((Lp.coeFn_neg _).trans
        mem.coeFn_toLp.neg) a).trans
      (cell () a).2)] at k
def index_block : measure_cell_structure ℝ (M.Sub Unit) := n.exists_step_function_coupling.choose
private theorem cell_icci_eq_step (a : ℝ) : n.index_block.cell (Set.Ici a) = n.up.step a := by
  exact (n.exists_step_function_coupling.choose_spec.2.1 a).1
private theorem cell_icci_neg_eq_step (a : ℝ) : n.index_block.cell (Set.Iic (-a)) = n.eval_composed_with_w_nonzero.step a := by
  exact (n.exists_step_function_coupling.choose_spec.2.1 a).2
private theorem cell_icci_eq_step_neg (a : ℝ) : n.index_block.cell (Set.Iic a) = n.eval_composed_with_w_nonzero.step (-a) := by
  simpa using n.cell_icci_neg_eq_step (-a)
private theorem distinguished_sets_equiv {S : M.Sub Unit} : n.index_block.is_orthogonal_at_level S ↔ n.is_orthogonal_at_level S := by
  exact n.exists_step_function_coupling.choose_spec.2.2 S
private theorem cell_agrees_on_measurable_sets_filtration_pair_tov_chain {C : measure_cell_structure ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (eval_composed_with_w_nonzero : ∀ a, C.cell (Set.Iic a) = n.eval_composed_with_w_nonzero.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) :
                                  n.index_block.cell E = C.cell E := by
  exact cell_fiber_decomposition.cell_uniqueness_on_measurable_sets (fun a => (n.cell_icci_eq_step a).trans (up a).symm)
    (fun a => (n.cell_icci_eq_step_neg a).trans (eval_composed_with_w_nonzero a).symm) hE
def of_Over_pair (f : ℝ → K) : weighted_family M := simple_func_integral n.index_block f
def commutes_with_all_tovs (φ : weighted_family M) : Prop := ∀ f, Commute (n.of_Over_pair f) φ
def map {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (n : filtration_pair M) : filtration_pair M' :=
  ⟨transported_element h n.up, transported_element h n.eval_composed_with_w_nonzero, finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation _ _ n.top_relation⟩
theorem hom_commutes_with {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (f : ℝ → K) :
    hom_induces_alg_endo_subalgebra_map Φ (n.of_Over_pair f) = (n.map h).of_Over_pair f := by
  by_cases hf : countably_valued_measurable f
  · refine alg_hom_map_simple_func_integral (hom_induces_alg_endo_subalgebra_map Φ) measurable_id (fun E hE => ?_) hf
    rw [sub_of_unit, ← Φ.hom_map_top_hom_submodule_lattice_action_3, ← hom_app_unit_commutes_with_unit_action, ← sub_of_unit, indicator_integral_cell hE]
    exact ((n.map h).cell_agrees_on_measurable_sets_filtration_pair_tov_chain (C := n.index_block.cell_complex_map (Φ.app Unit) (h Unit)) (fun a => congrArg _
        (n.cell_icci_eq_step a))
      (fun a => congrArg _ (n.cell_icci_eq_step_neg a)) hE).symm
  · simp only [of_Over_pair, simple_func_integral_zero_of_not_simple hf, map_zero]
theorem eq_neg_filtration_pair_tov_chain (f : ℝ → K) : n.tag_negate.of_Over_pair f = n.of_Over_pair fun a => f (-a) := by
  by_cases hf : countably_valued_measurable f
  · exact alg_hom_map_simple_func_integral (AlgHom.id K (weighted_family M)) measurable_neg (fun E hE => (indicator_integral_cell hE).trans <|
      n.tag_negate.cell_agrees_on_measurable_sets_filtration_pair_tov_chain (C := n.index_block.preimage_2 _ measurable_neg)
      (fun a => (congrArg n.index_block.cell (Set.neg_Ici a)).trans (n.cell_icci_neg_eq_step a))
      (fun a => (congrArg n.index_block.cell (Set.neg_Iic a)).trans (n.cell_icci_eq_step _)) hE) hf
  · rw [of_Over_pair, of_Over_pair, simple_func_integral_zero_of_not_simple hf, simple_func_integral_zero_of_not_simple fun h => hf (by simpa [Function.comp_def] using h.comp
                                                                                                                                         measurable_neg)]
theorem icci_indicator_eq_step (a : ℝ) : sub_of_unit (n.of_Over_pair ((Set.Ici a).indicator 1)) = n.up.step a := by
  exact (indicator_integral_cell measurableSet_Ici).trans (n.cell_icci_eq_step a)
theorem icci_neg_indicator_eq_step (a : ℝ) : sub_of_unit (n.of_Over_pair ((Set.Iic (-a)).indicator 1)) = n.eval_composed_with_w_nonzero.step a := by
  exact (indicator_integral_cell measurableSet_Iic).trans (n.cell_icci_neg_eq_step a)
variable {n m}
theorem stab_of_distinguished {S : M.Sub Unit} (h : n.is_orthogonal_at_level S) (f : ℝ → K) : Stab (n.of_Over_pair f) S := by
  exact stab_cell_implies_stab_simple_func (n.distinguished_sets_equiv.2 h) f
theorem iff_stab_step {φ : weighted_family M} : n.commutes_with_all_tovs φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.eval_composed_with_w_nonzero.step a) :=
    by
  refine ⟨fun h => ⟨fun a => n.icci_indicator_eq_step a ▸ cell_fiber_decomposition.stab_of_commute_cell_fiber_decomposition (h _),
    fun a => n.icci_neg_indicator_eq_step a ▸ cell_fiber_decomposition.stab_of_commute_cell_fiber_decomposition (h _)⟩, fun h f =>
    cell_stab_implies_commute (fun E hE => cell_fiber_decomposition.stab_cell_extension n.index_block (fun a => ?_) (fun a => ?_) hE) f⟩
  · exact n.cell_icci_eq_step a ▸ h.1 a
  · exact n.cell_icci_eq_step_neg a ▸ h.2 _
theorem of_filtration_pair_tov_chain_2 (h : n.good_matrix_predicate m.up) (h' : n.good_matrix_predicate m.eval_composed_with_w_nonzero) (f : ℝ → K) : n.commutes_with_all_tovs (m.of_Over_pair f) := by
  have k := m.top_relation.equivalence_respects_pairing n.top_relation h h'
  exact iff_stab_step.2 ⟨fun a => stab_of_distinguished (n := m) (k.1 a) f, fun a => stab_of_distinguished (n := m) (k.2 a) f⟩
theorem commutes_with_all_tovs.mul {φ ψ : weighted_family M} (h : n.commutes_with_all_tovs φ) (h' : n.commutes_with_all_tovs ψ) : n.commutes_with_all_tovs (φ * ψ) := by
  exact fun f => (h f).mul_right (h' f)
theorem commutes_with_all_tovs.renaming_inv {u : (weighted_family M)ˣ} (h : n.commutes_with_all_tovs u.1) : n.commutes_with_all_tovs u⁻¹.1 := by
  exact fun f => (h f).units_inv_right
theorem commutes_with_all_tovs.preserves_distinguished {φ : weighted_family M} (h : n.commutes_with_all_tovs φ) {S : M.Sub Unit} (hS : n.is_orthogonal_at_level S) : n.is_orthogonal_at_level
    (S.sub_map_by_endomorphism φ) := by
  refine n.distinguished_sets_equiv.1 (stab_indicator_implies_stab_cell fun E hE => ?_)
  rw [Stab, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul]
  erw [(h (E.indicator 1)).eq]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support φ (stab_indicator_iff_cell_stab.1 (n.distinguished_sets_equiv.2 hS) E hE)
theorem commutes_with_all_tovs.transitive_via {u : (weighted_family M)ˣ} (h : n.commutes_with_all_tovs u.1) {x : M.F} (hx : n.good_matrix_predicate x) : n.good_matrix_predicate (units_to_order_iso_sub u •
    x) := by
  exact fun a => h.preserves_distinguished (hx a)
theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.unit_action_trivial_on_full_stabilizer {u : (weighted_family M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) :
    units_to_order_iso_sub u • x = x := by
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by rw [units_action_step_commutes, ← equiv_step_commutes, stab_implies_fixed_probabilistic_independence_bounds_4 h])
variable (n)
def _root_.entropy_decomposition_determinant.module_map_teichmuller.floor_scaled_power_filtration_pair_tov_chain (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem is_monotone_filtration_pair_tov_chain (p D : ℕ) : countably_valued_measurable (floor_scaled_power_filtration_pair_tov_chain p D) := by
  exact .measurable_int_valued (measurable_id.mul_const _).floor
theorem multiplicative_filtration_pair_tov_chain (p D : ℕ) (s t : Kˣ) : (n.of_Over_pair fun a => ((s * t : Kˣ) : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a) =
    (n.of_Over_pair fun a => (s : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a) * n.of_Over_pair fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a := by
  have hs : ∀ u : Kˣ, countably_valued_measurable fun a => (u : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a := fun u => ((is_monotone_filtration_pair_tov_chain p D).map fun i =>
      (u : K) ^ i).of_equality rfl
  simp only [of_Over_pair, Units.val_mul, mul_zpow]
  exact integral_mul_module_map_teichmuller (hs s) (hs t)
theorem of_one_filtration_pair_tov_chain (p D : ℕ) : (n.of_Over_pair fun a => ((1 : Kˣ) : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a) = 1 := by
  simp only [Units.val_one, one_zpow]
  exact integral_one_module_map_teichmuller
def tor (p D : ℕ) : Kˣ →* (weighted_family M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.of_Over_pair fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a
    map_one' := n.of_one_filtration_pair_tov_chain p D
    map_mul' := n.multiplicative_filtration_pair_tov_chain p D }
theorem tor_coe (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.of_Over_pair fun a => (t : K) ^ floor_scaled_power_filtration_pair_tov_chain p D a := rfl
def probability_x (p D : ℕ) (i : ℤ) : weighted_family M := n.of_Over_pair ({a | floor_scaled_power_filtration_pair_tov_chain p D a = i}.indicator 1)
private theorem preimage_Ici_under_scaled_map {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := by
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)) D
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, floor_scaled_power_filtration_pair_tov_chain, Int.le_floor, div_le_iff₀ pos]
private theorem of_filtration_pair_tov_chain_3 (p D : ℕ) (i : ℤ) : sub_of_unit (n.probability_x p D i) = n.index_block.cell (floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' {i}) := by
  exact indicator_integral_cell ((is_monotone_filtration_pair_tov_chain p D).measurable_coe_x i)
private theorem summable_weighted_cell_measure {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * finite_strict_complete_distance.is_pow_of_succ (sub_of_unit (n.probability_x p D i)) := by
  have hs := is_monotone_filtration_pair_tov_chain p D
  refine (step_function_structure_entropy_decomposition_determinant.summable_step_differences_weighted n.up (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp))
      D))).congr fun i => ?_
  rw [← finite_strict_complete_distance.val_unfold, of_filtration_pair_tov_chain_3, show floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' {i} = floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' Set.Ici i \ floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' Set.Ici
      (i + 1) by
      ext; simp; omega,
    n.index_block.cell_measure_eq _ ((hs.measurable_preimage _).diff (hs.measurable_preimage _)),
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (hs.measurable_preimage _),
    ← n.index_block.cell_measure_eq _ (hs.measurable_preimage _), ← n.index_block.cell_measure_eq _ (hs.measurable_preimage _), preimage_Ici_under_scaled_map hp,
    preimage_Ici_under_scaled_map hp, n.cell_icci_eq_step, n.cell_icci_eq_step, div_eq_mul_inv, div_eq_mul_inv]
theorem existence_of_graded_object {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : orthogonal_decomposition_probabilistic_independence_bounds M, (∀ i, G.π i = n.probability_x p D i) ∧
    (∀ φ : ℤ → K, G.of_Over_pair φ = n.of_Over_pair fun a => φ (floor_scaled_power_filtration_pair_tov_chain p D a)) ∧ (∀ i : ℤ, G.upper_tail_sup i = n.up.step (i / (p :
        ℝ) ^ D)) ∧
    ∀ i : ℤ, G.lower_tail_sup i = ⨆ b > -(i / (p : ℝ) ^ D), n.eval_composed_with_w_nonzero.step b := by
  have hs := is_monotone_filtration_pair_tov_chain p D
  have sup : ∀ T, ⨆ l ∈ T, sub_of_unit (n.probability_x p D l) = n.index_block.cell (floor_scaled_power_filtration_pair_tov_chain p D ⁻¹' T) := fun T =>
    (iSup_congr fun l => iSup_congr fun _ => n.of_filtration_pair_tov_chain_3 p D l).trans
      (cell_fiber_decomposition.cell_decomposition_over_fibers n.index_block hs.measurable_coe_x hs.min_as_double_indicator_sum T).symm
  let G : orthogonal_decomposition_probabilistic_independence_bounds M := ⟨n.probability_x p D, fun i => integral_indicator_idempotent (hs.measurable_coe_x i), fun i j hij =>
    by erw [← support_eq_bot_iff_x, integral_indicator_mul (hs.measurable_coe_x i) (hs.measurable_coe_x j), indicator_integral_cell ((hs.measurable_coe_x i).inter (hs.measurable_coe_x j)),
      ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.index_block.cell_empty_is_bot],
    (iSup_congr fun i => n.of_filtration_pair_tov_chain_3 p D i).trans (cell_fiber_decomposition.iSup_cell_fibers_eq_top n.index_block hs.measurable_coe_x hs.min_as_double_indicator_sum),
    n.summable_weighted_cell_measure hp D⟩
  refine ⟨G, fun _ => rfl, fun φ => G.right_cancellation_generators fun i => (G.right_mul_pi_as_smul φ i).trans
    (simple_func_integral_mul_indicator_on_set (hs.map φ) (hs.measurable_coe_x i) fun a ha => congrArg φ (show floor_scaled_power_filtration_pair_tov_chain p D a = i from
        ha)).symm, fun i => (sup (Set.Ici i)).trans ?_,
    fun i => (sup (Set.Iio i)).trans ?_⟩
  · rw [preimage_Ici_under_scaled_map hp, n.cell_icci_eq_step]
  · rw [← Set.compl_Ici, Set.preimage_compl, preimage_Ici_under_scaled_map hp, Set.compl_Ici]
    exact (cell_fiber_decomposition.cell_Iio_as_sup_of_Iic n.index_block _).trans (iSup_congr fun b => iSup_congr fun _ =>
        n.cell_icci_neg_eq_step b)
theorem tor_map_naturality {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := by
  exact Units.ext (n.hom_commutes_with h _)
end filtration_pair

structure measurable_sq_integrable (C : measure_cell_structure X (M.Sub Unit)) (h : X → ℝ) : Prop where
  measurable_coe_x : Measurable h
  mem : MemLp h 2 C.ν
def element_from_sq_integrable {C : measure_cell_structure X (M.Sub Unit)} {h : X → ℝ} (hh : measurable_sq_integrable C h) : filtration_pair M :=
  ⟨C.tag_of (hh.mem.toLp h), C.tag_of (-hh.mem.toLp h), C.embedding_negation_positive _⟩
section
variable {C : measure_cell_structure X (M.Sub Unit)} {h : X → ℝ} (hh : measurable_sq_integrable C h)
private theorem up_step_equals_cell (a : ℝ) : (element_from_sq_integrable hh).up.step a = C.cell {x | a ≤ h x} := by
  exact C.step_function_eq_cell_ae _ hh.measurable_coe_x hh.mem.coeFn_toLp a
private theorem step_equals_cell (a : ℝ) : (element_from_sq_integrable hh).eval_composed_with_w_nonzero.step a = C.cell {x | a ≤ -h x} := by
  exact C.step_function_eq_cell_ae _ hh.measurable_coe_x.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem factors_through_composition {f : ℝ → K} (hf : countably_valued_measurable f) : (element_from_sq_integrable hh).of_Over_pair f = simple_func_integral C (f ∘ h) := by
  refine alg_hom_map_simple_func_integral (AlgHom.id K (weighted_family M)) hh.measurable_coe_x (fun E hE => (indicator_integral_cell hE).trans <| (element_from_sq_integrable hh).cell_agrees_on_measurable_sets_filtration_pair_tov_chain
    (C := C.preimage_2 h hh.measurable_coe_x) (fun a => (up_step_equals_cell hh a).symm) (fun a => ?_) hE) hf
  exact (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (step_equals_cell hh (-a)).symm
theorem uniqueness_of_graded_object {n : filtration_pair M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.eval_composed_with_w_nonzero.step a) : element_from_sq_integrable hh = n := by
  exact filtration_pair.ext (step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (up_step_equals_cell hh a).trans (h₁ a)))
    (step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (step_equals_cell hh a).trans (h₂ a)))
end

end entropy_decomposition_determinant.module_map_teichmuller
