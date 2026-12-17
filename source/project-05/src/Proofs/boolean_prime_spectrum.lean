module

public import Proofs.measure_cell_lattice

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.boolean_lattice_measure_representation
variable {B : Type*} [BooleanAlgebra B]

def prime_ideals (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def basic_open_set (b : B) : Set (prime_ideals B) := {I | b ∉ I.1}

theorem basic_open_top_is_univ : basic_open_set (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem basic_open_bot_is_empty : basic_open_set (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem basic_open_monotone {a b : B} (h : a ≤ b) : basic_open_set a ⊆ basic_open_set b := fun I ha hb => ha (I.1.lower h hb)

theorem basic_open_sup_is_union (a b : B) : basic_open_set (a ⊔ b) = basic_open_set a ∪ basic_open_set b := by
  ext I
  simp only [basic_open_set, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem basic_open_inf_is_inter (a b : B) : basic_open_set (a ⊓ b) = basic_open_set a ∩ basic_open_set b :=
  (subset_inter (basic_open_monotone inf_le_left) (basic_open_monotone inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem basic_open_compl_is_compl (a : B) : basic_open_set aᶜ = (basic_open_set a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (basic_open_inf_is_inter _ _).symm.trans (by rw [inf_compl_eq_bot, basic_open_bot_is_empty, bot_eq_empty])
  · exact (basic_open_sup_is_union _ _).symm.trans (by rw [sup_compl_eq_top, basic_open_top_is_univ, top_eq_univ])

theorem basic_open_sdiff_is_sdiff (a b : B) : basic_open_set (a \ b) = basic_open_set a \ basic_open_set b := by
  rw [_root_.sdiff_eq, basic_open_inf_is_inter, basic_open_compl_is_compl, Set.sdiff_eq]

theorem exists_common_set_in_family {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ basic_open_set (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem empty_set_implies_bot {b : B} (h : basic_open_set b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := exists_common_set_in_family (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem subset_implies_le {a b : B} (h : basic_open_set a ⊆ basic_open_set b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (empty_set_implies_bot (by rw [basic_open_sdiff_is_sdiff, Set.sdiff_eq_empty.2 h]))

theorem is_injective_boolean_lattice_measure_representation : Function.Injective (basic_open_set : B → Set (prime_ideals B)) :=
  fun _ _ h => (subset_implies_le h.le).antisymm (subset_implies_le h.ge)

theorem range_is_set_ring_boolean_lattice_measure_representation_2 : IsSetRing (range (basic_open_set : B → Set (prime_ideals B))) where
  empty_mem := ⟨⊥, basic_open_bot_is_empty⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, basic_open_sup_is_union a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, basic_open_sdiff_is_sdiff a b⟩

instance : MeasurableSpace (prime_ideals B) := .generateFrom (range basic_open_set)

theorem sets_are_measurable (b : B) : MeasurableSet (basic_open_set b) := .basic _ ⟨b, rfl⟩

theorem caratheodory_extension_from_valuation (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (prime_ideals B), ∀ b, ν (basic_open_set b) = v b := by
  have inv : ∀ b : B, Function.invFun basic_open_set (basic_open_set b) = b := Function.leftInverse_invFun is_injective_boolean_lattice_measure_representation
  let m : AddContent ℝ≥0∞ (range (basic_open_set : B → Set (prime_ideals B))) :=
    range_is_set_ring_boolean_lattice_measure_representation_2.addContent_of_union (fun s => v (Function.invFun basic_open_set s))
      (by rw [← basic_open_bot_is_empty, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← basic_open_sup_is_union, inv, inv, inv]
        exact add a b (disjoint_iff.2 (empty_set_implies_bot (by rw [basic_open_inf_is_inter, h.inter_eq]))))
  have hm : ∀ b, m (basic_open_set b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum range_is_set_ring_boolean_lattice_measure_representation_2 fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero range_is_set_ring_boolean_lattice_measure_representation_2 m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => basic_open_set (b n) := funext fun n => (hb n).symm
      have anticomm_relation : Antitone b := fun i j h => subset_implies_le (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := exists_common_set_in_family anticomm_relation ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((anticomm_relation hk).trans_eq hn), bot]
  exact ⟨m.measure range_is_set_ring_boolean_lattice_measure_representation_2.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq range_is_set_ring_boolean_lattice_measure_representation_2.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [valued_complete_lattice L] (ι : BoundedLatticeHom B L)

theorem exists_finite_measure_with_given_values : ∃ ν : Measure (prime_ideals B), IsFiniteMeasure ν ∧ ∀ b, ν.real (basic_open_set b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := caratheodory_extension_from_valuation (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, valued_complete_lattice.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := valued_lattice.val_add_lattice (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, valued_complete_lattice.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 _) (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← basic_open_top_is_univ, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (prime_ideals B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (basic_open_set b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem ae_eq_implies_eq_boolean_lattice_measure_representation_2 {a b : B} (h : basic_open_set a =ᵐ[ν] basic_open_set b) : a = b := by
  have le : ∀ {a b : B}, basic_open_set a ≤ᵐ[ν] basic_open_set b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((valued_complete_lattice.val_nonpos_eq_bot ?_).trans ι.map_bot'.symm))
    rw [← hν, basic_open_sdiff_is_sdiff, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  exact (le h.le).antisymm (le h.symm.le)

theorem measurable_set_ae_eq_basic_set (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (prime_ideals B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] basic_open_set b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [basic_open_bot_is_empty]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [basic_open_compl_is_compl]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, basic_open_set (b n) = ⋃ n, basic_open_set (partialSups b n) := by
      refine (iUnion_mono fun n => basic_open_monotone (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => basic_open_set (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, basic_open_sup_is_union]
        exact union_subset ih (subset_iUnion (fun n => basic_open_set (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => basic_open_set (partialSups b n)) fun _ _ h => basic_open_monotone (mono h))
    have lim' := valued_complete_lattice.val_monotone_tendsto_iSup (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => basic_open_monotone (le n)) ?_
      (MeasurableSet.iUnion fun n => sets_are_measurable _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem exists_cell_decomposition (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : measure_cell_structure (prime_ideals B) L, (∀ b, C.cell (basic_open_set b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := exists_finite_measure_with_given_values ι
  have rep : ∀ E : Set (prime_ideals B), ∃ b, MeasurableSet E → E =ᵐ[ν] basic_open_set b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (measurable_set_ae_eq_basic_set inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (prime_ideals B)} {b : B}, MeasurableSet E → E =ᵐ[ν] basic_open_set b → r E = b := fun hE h =>
    ae_eq_implies_eq_boolean_lattice_measure_representation_2 inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (sets_are_measurable b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq .univ basic_open_top_is_univ.symm.eventuallyEq)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (basic_open_inf_is_inter (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (basic_open_sup_is_union (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end entropy_decomposition_determinant.boolean_lattice_measure_representation
