module

public import Proofs.unit_subobject_action
public import Proofs.coupling_step_functions

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.cell_fiber_decomposition
open entropy_decomposition_determinant.probabilistic_independence_bounds

section higher_structure_transfer
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem preimage_eq_iUnion_of_singletons (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f x, h, x, rfl⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.2.1⟩

theorem measurable_preimage_countable_range_cell_fiber_decomposition_2 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [preimage_eq_iUnion_of_singletons]
  exact .iUnion fun k => hm k

theorem summable_measure_of_fibers (ν : Measure X) [IsFiniteMeasure ν] (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) :=
  summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => by
    rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
    exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [valued_complete_lattice L] (C : measure_cell_structure X L)

theorem cell_monotone_subset_cell_fiber_decomposition_2 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cell_monotone_ae hE hF h.eventuallyLE

theorem cell_iUnion_eq_iSup {J : Type} [Countable J] {E : J → Set X} (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  rcases isEmpty_or_nonempty J with _ | _
  · rw [Set.iUnion_of_empty, iSup_of_empty, C.cell_empty_eq_bot]
  · obtain ⟨g, hg⟩ := exists_surjective_nat J
    rw [← hg.iUnion_comp, ← hg.iSup_comp]
    exact C.cell_countable_union fun n => hE (g n)

theorem cell_preimage_eq_iSup_fibers (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  refine le_antisymm ?_ (iSup₂_le fun k hk => cell_monotone_subset_cell_fiber_decomposition_2 C (hm k) (measurable_preimage_countable_range_cell_fiber_decomposition_2 hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  rw [preimage_eq_iUnion_of_singletons, cell_iUnion_eq_iSup C fun k => hm _]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem iSup_cell_fibers_eq_top (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.cell_univ_eq_top] using (cell_preimage_eq_iSup_fibers C hm hc Set.univ).symm

theorem tendsto_cell_complement_fibers_zero (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have image_measurable_set := measurable_preimage_countable_range_cell_fiber_decomposition_2 hm hc
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t h =>
    cell_monotone_subset_cell_fiber_decomposition_2 C (image_measurable_set _) (image_measurable_set _) (Set.preimage_mono h)
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = C.cell Set.univ := by
    rw [C.cell_univ_eq_top, ← top_le_iff, ← iSup_cell_fibers_eq_top C hm hc]
    exact iSup_le fun k => le_iSup_of_le {k} (by rw [Finset.coe_singleton])
  have lim := (valued_complete_lattice.val_monotone_tendsto_iSup mono).const_sub (C.ν.real Set.univ)
  rw [top, C.cell_measure_eq _ .univ, sub_self] at lim
  exact lim.congr fun s => by rw [C.cell_measure_eq _ (image_measurable_set _), C.cell_measure_eq _ (image_measurable_set _).compl, measureReal_compl (image_measurable_set _)]
end higher_structure_transfer

theorem measurable_set_induction {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have gen : Real.measurableSpace = .generateFrom (Set.range Set.Ici) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)
  have both : ∀ E, MeasurableSet[.generateFrom (Set.range Set.Ici)] E → P E ∧ P Eᶜ := fun E hE => by
    induction E, hE using MeasurableSpace.generateFrom_induction with
    | hC E mem _ =>
      obtain ⟨a, rfl⟩ := mem
      obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
      refine ⟨Ici a, ?_⟩
      rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim]
      exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic _
    | empty => exact ⟨empty, Set.compl_empty ▸ univ⟩
    | compl E _ h => exact ⟨h.2, (compl_compl E).symm ▸ h.1⟩
    | iUnion E hE h =>
      have image_measurable_set : ∀ n, MeasurableSet (E n) := fun n => gen.ge _ (hE n)
      refine ⟨iUnion E image_measurable_set fun n => (h n).1, ?_⟩
      rw [Set.compl_iUnion]
      exact iInter _ (fun n => (image_measurable_set n).compl) fun n => (h n).2
  exact (both E (gen.le _ hE)).1

section Line
variable {L : Type*} [valued_complete_lattice L]

theorem cell_agrees_on_measurable_sets_cell_fiber_decomposition {C C' : measure_cell_structure ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E :=
  measurable_set_induction (P := fun E => C.cell E = C'.cell E) Ici Iic (by rw [C.cell_empty_eq_bot, C'.cell_empty_eq_bot])
    (by rw [C.cell_univ_eq_top, C'.cell_univ_eq_top])
    (fun E hE h => by rw [C.cell_countable_union hE, C'.cell_countable_union hE, iSup_congr h])
    (fun E hE h => by rw [C.cell_countable_inter hE, C'.cell_countable_inter hE, iInf_congr h]) hE

theorem cell_Iio_as_iSup_Iic (C : measure_cell_structure ℝ L) (a : ℝ) : C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  refine le_antisymm ?_ (iSup₂_le fun b hb => cell_monotone_subset_cell_fiber_decomposition_2 C measurableSet_Iic measurableSet_Iio
    (Set.Iic_subset_Iio.2 (neg_lt.1 hb)))
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim, C.cell_countable_union fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (neg_lt_neg (lt n)) (by rw [neg_neg])
end Line

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {e φ : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem valuation_smul_eq_valuation {a : K} (ha : a ≠ 0) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : implies_of_pred (a • φ) = implies_of_pred φ :=
  le_antisymm (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_smul_le_submodule_lattice_operations_2 a φ ⊤)
    ((congrArg implies_of_pred (inv_smul_smul₀ ha φ)).ge.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_smul_le_submodule_lattice_operations_2 a⁻¹ (a • φ) ⊤))

theorem cancel_mul_of_spanning_valuations {J : Type} {π : J → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (top : ⨆ j, implies_of_pred (π j) = ⊤) {u v : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← support_eq_bot_iff_2, implies_of_pred, ← top, finite_strict_complete_distance.sub_map_iSup]
  exact iSup_eq_bot.2 fun j => by rw [← support_mul_anti_mul, sub_mul, h, sub_self, support_eq_bot_iff_2]

theorem norm_le_of_tendsto_approx {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot] {ψ : α → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (lim : Tendsto (fun n => finite_strict_complete_distance.rank_in_subset (φ - ψ n)) l (𝓝 0)) (h : ∀ n, S.map_algEndo (ψ n) ≤ T) : S.map_algEndo φ ≤ T := by
  refine finite_strict_complete_distance.measure_limit_le (T := fun n => implies_of_pred (φ - ψ n)) lim (.of_forall fun n => ?_)
  conv_lhs => rw [← add_sub_cancel (ψ n) φ]
  exact (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_add_le _ _ S).trans (sup_le_sup (h n) (support_action_le_support _ S))

theorem stab_idempotent_commute (he : e * e = e) (h₁ : Stab φ (implies_of_pred e)) (h₂ : Stab φ (implies_of_pred (1 - e))) : Commute e φ := by
  have image : e * (φ * e) = φ * e := (support_le_idempotent_iff he).1 ((support_mul_anti_mul φ e).trans_le h₁)
  have kernel : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (support_le_idempotent_iff (IsIdempotentElem.one_sub he)).1 ((support_mul_anti_mul φ _).trans_le h₂)
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, image, sub_eq_zero] at kernel
  exact kernel

theorem stab_of_commute_element (h : Commute e φ) : Stab φ (implies_of_pred e) := by
  rw [Stab, ← support_mul_anti_mul, ← h.eq]
  exact support_mul_le_left e φ

theorem stab_of_cell_measurable_set (C : measure_cell_structure ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) : Stab φ (C.cell E) := by
  refine measurable_set_induction (P := fun E => Stab φ (C.cell E)) Ici Iic ?_ ?_ (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cell_empty_eq_bot]
    exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_2 φ).le
  · rw [C.cell_univ_eq_top]
    exact le_top
  · rw [C.cell_countable_union hE, Stab, finite_strict_complete_distance.sub_map_iSup]
    exact iSup_mono h
  · rw [C.cell_countable_inter hE]
    exact le_iInf fun n => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le φ (iInf_le _ n)).trans (h n)

end entropy_decomposition_determinant.module_map_teichmuller.cell_fiber_decomposition
