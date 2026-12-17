module

public import Proofs.unit_subobject_action
public import Proofs.cell_decomposition_lp_embedding

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.cell_fiber_decomposition
open entropy_decomposition_determinant.probabilistic_independence_bounds

section higher_structure_transfer
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem preimage_as_union_of_fibers (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp

theorem measurable_preimage_countable_range_cell_fiber_decomposition_3 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [preimage_as_union_of_fibers f T]
  exact .iUnion fun k => hm k.1

theorem summable_fiber_measures (ν : Measure X) [IsFiniteMeasure ν]
    (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) := by
  refine summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => ?_
  rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
  exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [valued_complete_lattice L] (C : measure_cell_structure X L)

theorem cell_monotone_subset_cell_fiber_decomposition_3 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F :=
  C.cell_monotone_ae_subset hE hF h.eventuallyLE

theorem cell_countable_union_sup {J : Type} [Countable J] {E : J → Set X}
    (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  cases isEmpty_or_nonempty J
  · simp [C.cell_empty_is_bot]
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  rw [← hg.iUnion_comp E, ← hg.iSup_comp fun j => C.cell (E j)]
  exact C.cell_union_eq_iSup fun n => hE (g n)

theorem cell_decomposition_over_fibers (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  refine le_antisymm ?_ (iSup₂_le fun k hk => cell_monotone_subset_cell_fiber_decomposition_3 C (hm k) (measurable_preimage_countable_range_cell_fiber_decomposition_3 hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [preimage_as_union_of_fibers f T, cell_countable_union_sup C fun k : ↥(T ∩ Set.range f) => hm k.1]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem iSup_cell_fibers_eq_top (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.cell_univ_eq_top] using (cell_decomposition_over_fibers C hm hc Set.univ).symm

theorem cell_complement_tendsto_zero (hm : ∀ k, MeasurableSet (f ⁻¹' {k}))
    (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have hs := fun s : Finset β => measurable_preimage_countable_range_cell_fiber_decomposition_3 hm hc (s : Set β)
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t hst =>
    cell_monotone_subset_cell_fiber_decomposition_3 C (hs s) (hs t) (Set.preimage_mono (Finset.coe_subset.2 hst))
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = ⊤ :=
    top_unique ((iSup_cell_fibers_eq_top C hm hc).ge.trans (iSup_le fun k => le_iSup_of_le {k} (by simp)))
  have lim := (valued_complete_lattice.monotone_val_tendsto_iSup mono).const_sub (val (⊤ : L))
  rw [top, sub_self] at lim
  refine lim.congr fun s => ?_
  rw [C.cell_measure_eq _ (hs s).compl, measureReal_compl (hs s), ← C.cell_measure_eq _ (hs s),
    ← C.cell_measure_eq _ .univ, C.cell_univ_eq_top]
end higher_structure_transfer

theorem measurable_set_generation_principle {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have g := borel_eq_generateFrom_Ici ℝ
  refine (MeasurableSpace.generateFrom_induction _ (fun s _ => P s ∧ P sᶜ) ?_ ?_ ?_ ?_ E
    (g.le E hE)).1
  · rintro _ ⟨a, rfl⟩ -
    obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
    refine ⟨Ici a, ?_⟩
    rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht]
    exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic (u n)
  · exact ⟨empty, by simpa using univ⟩
  · exact fun t _ h => ⟨h.2, by simpa using h.1⟩
  · refine fun s hs h => ⟨iUnion s (fun n => g.ge _ (hs n)) fun n => (h n).1, ?_⟩
    rw [Set.compl_iUnion]
    exact iInter _ (fun n => (g.ge _ (hs n)).compl) fun n => (h n).2

section Line
variable {L : Type*} [valued_complete_lattice L]

theorem cell_uniqueness_on_measurable_sets {C C' : measure_cell_structure ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E := by
  refine measurable_set_generation_principle (P := fun E => C.cell E = C'.cell E) Ici Iic
    (by rw [C.cell_empty_is_bot, C'.cell_empty_is_bot]) (by rw [C.cell_univ_eq_top, C'.cell_univ_eq_top])
    (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cell_union_eq_iSup hE, C'.cell_union_eq_iSup hE]; exact iSup_congr h
  · rw [C.cell_inter_eq_iInf hE, C'.cell_inter_eq_iInf hE]; exact iInf_congr h

theorem cell_Iio_as_sup_of_Iic (C : measure_cell_structure ℝ L) (a : ℝ) :
    C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
  refine le_antisymm ?_ (iSup₂_le fun b hb => cell_monotone_subset_cell_fiber_decomposition_3 C measurableSet_Iic measurableSet_Iio
    fun x hx => Set.mem_Iio.2 (lt_of_le_of_lt hx (by linarith)))
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht, C.cell_union_eq_iSup fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (by linarith [hlt n]) (by simp)
end Line

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {e φ : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem smem_smul_mem_smem {a : K} (ha : a ≠ 0) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : proj_first_component (a • φ) = proj_first_component φ := by
  refine le_antisymm (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_smul_le_submodule_lattice_operations_2 a φ (⊤ : M.Sub Unit)) ?_
  have h := matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_smul_le_submodule_lattice_operations_2 a⁻¹ (a • φ) (⊤ : M.Sub Unit)
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h

theorem cancellation_via_dense_family {J : Type} {π : J → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (top : ⨆ j, proj_first_component (π j) = ⊤)
    {u v : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← support_eq_bot_iff_x, proj_first_component, ← top, finite_strict_complete_distance.seminorm_iSup_eq_iSup]
  simp [← support_mul_anti_mul, sub_mul, h, support_eq_bot_iff_x]

theorem stab_closed_under_limit {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (lim : Tendsto (fun n => finite_strict_complete_distance.rank_in_subset (φ - ψ n)) l (𝓝 0))
    (h : ∀ n, S.sub_map_by_endomorphism (ψ n) ≤ T) : S.sub_map_by_endomorphism φ ≤ T := by
  refine finite_strict_complete_distance.rank_le_of_tendsto_zero (T := fun n => proj_first_component (φ - ψ n)) (by simpa only [norm_eval_eq_apply] using lim)
    (.of_forall fun n => (add_sub_cancel (ψ n) φ ▸ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le (ψ n) (φ - ψ n) S).trans
      (sup_le_sup (h n) (sub_norm_le_global_norm _ _)))

theorem stab_commute_of_idempotent (he : e * e = e) (h₁ : Stab φ (proj_first_component e)) (h₂ : Stab φ (proj_first_component (1 - e))) :
    Commute e φ := by
  have a := (support_le_idempotent_iff he).1 ((support_mul_anti_mul φ e).trans_le h₁)
  have b := (support_le_idempotent_iff (IsIdempotentElem.one_sub he)).1 ((support_mul_anti_mul φ (1 - e)).trans_le h₂)
  calc e * φ = e * (φ * e) + (φ * (1 - e) - (1 - e) * (φ * (1 - e))) := by noncomm_ring
    _ = φ * e := by rw [b, sub_self, add_zero, a]

theorem stab_of_commute_cell_fiber_decomposition (h : Commute e φ) : Stab φ (proj_first_component e) := by
  show (proj_first_component e).sub_map_by_endomorphism φ ≤ proj_first_component e
  rw [← support_mul_anti_mul, ← h.eq]
  exact support_mul_le_left e φ

theorem stab_cell_extension (C : measure_cell_structure ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) :
    Stab φ (C.cell E) := by
  refine measurable_set_generation_principle (P := fun E => Stab φ (C.cell E)) Ici Iic
    (by rw [Stab, C.cell_empty_is_bot]; exact (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot φ).le)
    (by rw [Stab, C.cell_univ_eq_top]; exact le_top)
    (fun E hE h => by rw [Stab, C.cell_union_eq_iSup hE, finite_strict_complete_distance.seminorm_iSup_eq_iSup]; exact iSup_mono h)
    (fun E hE h => by
      rw [Stab, C.cell_inter_eq_iInf hE]
      exact le_iInf fun n => (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support φ (iInf_le _ n)).trans (h n)) hE

end entropy_decomposition_determinant.module_map_teichmuller.cell_fiber_decomposition
