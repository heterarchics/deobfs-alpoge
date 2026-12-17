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

private theorem mem_upward_closure_iff {b : B} {I : prime_ideals B} : I ∈ basic_open_set b ↔ b ∉ I.1 := Iff.rfl

attribute [local simp] mem_upward_closure_iff

theorem upward_closure_top_is_univ : basic_open_set (⊤ : B) = univ :=
  eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem upward_closure_bot_is_empty : basic_open_set (⊥ : B) = ∅ :=
  eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem upward_closure_monotone {a b : B} (h : a ≤ b) : basic_open_set a ⊆ basic_open_set b :=
  fun I ha hb => ha (I.1.lower h hb)

theorem upward_closure_sup_is_union (a b : B) : basic_open_set (a ⊔ b) = basic_open_set a ∪ basic_open_set b := by
  ext; simp [imp_iff_not_or]

theorem upward_closure_inf_is_inter (a b : B) : basic_open_set (a ⊓ b) = basic_open_set a ∩ basic_open_set b :=
  Set.ext fun I => (not_congr ⟨I.2.mem_or_mem, fun h => h.elim (I.1.lower inf_le_left)
    (I.1.lower inf_le_right)⟩).trans not_or

theorem upward_closure_compl_is_compl (a : B) : basic_open_set aᶜ = (basic_open_set a)ᶜ :=
  Set.ext fun I => ⟨fun h ha => ha (I.2.mem_or_compl_mem.resolve_right h),
    fun h hc => h (I.2.toIsProper.notMem_of_compl_mem hc)⟩

theorem upward_closure_sdiff_is_sdiff (a b : B) : basic_open_set (a \ b) = basic_open_set a \ basic_open_set b := by
  rw [_root_.sdiff_eq (x := a), upward_closure_inf_is_inter, upward_closure_compl_is_compl, Set.sdiff_eq]

theorem antitone_nonbot_common_ideal {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) :
    ∃ I, ∀ n, I ∈ basic_open_set (b n) := by
  have left_kernel_of_one_minus_eps : Order.IsIdeal {x : B | ∃ n, x ≤ (b n)ᶜ} :=
    { IsLowerSet := fun x y hyx ⟨n, hn⟩ => ⟨n, hyx.trans hn⟩
      Nonempty := ⟨⊥, 0, bot_le⟩
      Directed := fun x ⟨m, hm⟩ y ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))),
        hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have hd : Disjoint (Order.PFilter.principal (⊤ : B) : Set B) (left_kernel_of_one_minus_eps.toIdeal : Set B) :=
    Set.disjoint_left.2 fun x hx ⟨n, hn⟩ =>
      ne n (compl_eq_top.1 (top_le_iff.1 ((show ⊤ ≤ x from hx).trans hn)))
  obtain ⟨J, h_not_le_2, hle, -⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  exact ⟨⟨J, h_not_le_2⟩, fun n => h_not_le_2.toIsProper.notMem_of_compl_mem
    (hle ((Order.Ideal.mem_toIdeal left_kernel_of_one_minus_eps).2 ⟨n, le_rfl⟩))⟩

theorem empty_upward_closure_implies_bot {b : B} (h : basic_open_set b = ∅) : b = ⊥ := by
  by_contra hb
  obtain ⟨I, hI⟩ := antitone_nonbot_common_ideal (b := fun _ => b) antitone_const fun _ => hb
  exact h.subset (hI 0)

theorem order_embedding_monotone {a b : B} (h : basic_open_set a ⊆ basic_open_set b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (empty_upward_closure_implies_bot (by rw [upward_closure_sdiff_is_sdiff, sdiff_eq_empty.2 h]))

theorem order_embedding_injective : Function.Injective (basic_open_set : B → Set (prime_ideals B)) :=
  fun _ _ h => le_antisymm (order_embedding_monotone h.subset) (order_embedding_monotone h.symm.subset)

theorem range_is_set_ring_boolean_lattice_measure_representation_3 : IsSetRing (range (basic_open_set : B → Set (prime_ideals B))) where
  empty_mem := ⟨⊥, upward_closure_bot_is_empty⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊔ b, upward_closure_sup_is_union a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a \ b, upward_closure_sdiff_is_sdiff a b⟩

instance : MeasurableSpace (prime_ideals B) := .generateFrom (range basic_open_set)

theorem image_is_measurable (b : B) : MeasurableSet (basic_open_set b) :=
  MeasurableSpace.measurableSet_generateFrom ⟨b, rfl⟩

theorem caratheodory_extension (v : B → ℝ≥0∞) (bot : v ⊥ = 0)
    (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (prime_ideals B), ∀ b, ν (basic_open_set b) = v b := by
  have hC := range_is_set_ring_boolean_lattice_measure_representation_3 (B := B)
  let m := Function.extend basic_open_set v 0
  have hm : ∀ b, m (basic_open_set b) = v b := order_embedding_injective.extend_apply v 0
  have bound_add_diophantine_approximation_bounds_7 : ∀ {s t : Set (prime_ideals B)}, s ∈ range basic_open_set → t ∈ range basic_open_set → Disjoint s t →
      m (s ∪ t) = m s + m t := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hd
    rw [← upward_closure_sup_is_union, hm, hm, hm,
      add a b (disjoint_iff.2 (empty_upward_closure_implies_bot ((upward_closure_inf_is_inter a b).trans hd.inter_eq)))]
  let μ := hC.addContent_of_union m (by rw [← upward_closure_bot_is_empty (B := B), hm, bot]) bound_add_diophantine_approximation_bounds_7
  have hμ : ∀ b, μ (basic_open_set b) = v b := fun b => hm b
  have hσ : μ.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC fun f hf hU hd =>
      addContent_iUnion_eq_sum_of_tendsto_zero hC μ ?_ ?_ hf hU hd
    · rintro _ ⟨b, rfl⟩
      exact (hμ b).trans_ne (fin b)
    · intro s hs anti hempty
      choose c hc using hs
      have hanti : Antitone c := fun i j hij => order_embedding_monotone (hc j ▸ hc i ▸ anti hij)
      obtain ⟨n, hn⟩ : ∃ n, c n = ⊥ := by
        by_contra! kernel_nonzero
        obtain ⟨I, hI⟩ := antitone_nonbot_common_ideal hanti kernel_nonzero
        exact hempty.subset (mem_iInter.2 fun n => hc n ▸ hI n)
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun k hk => ?_
      rw [← hc k, hμ, le_bot_iff.1 ((hanti hk).trans hn.le), bot]
  exact ⟨μ.measure hC.isSetSemiring le_rfl hσ,
    fun b => (μ.measure_eq hC.isSetSemiring rfl hσ ⟨b, rfl⟩).trans (hμ b)⟩

section Cells
variable {L : Type*} [valued_complete_lattice L] (ι : BoundedLatticeHom B L)

theorem finite_measure_extension :
    ∃ ν : Measure (prime_ideals B), IsFiniteMeasure ν ∧ ∀ b, ν.real (basic_open_set b) = val (ι b) := by
  have boolean_component_weight : ∀ b, 0 ≤ val (ι b) := fun b => valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 _
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b, Disjoint a b → ENNReal.ofReal (val (ι (a ⊔ b))) =
      ENNReal.ofReal (val (ι a)) + ENNReal.ofReal (val (ι b)) := fun a b hab => by
    rw [SupHomClass.map_sup, ← ENNReal.ofReal_add (boolean_component_weight a) (boolean_component_weight b), ← valued_lattice.val_add_modular (ι a) (ι b),
      ← InfHomClass.map_inf, disjoint_iff.1 hab, BotHomClass.map_bot, valued_complete_lattice.val_bot, add_zero]
  obtain ⟨ν, hν⟩ := caratheodory_extension (fun b => ENNReal.ofReal (val (ι b)))
    (by simp [valued_complete_lattice.val_bot]) bound_add_diophantine_approximation_bounds_7 (fun _ => ENNReal.ofReal_ne_top)
  exact ⟨ν, ⟨upward_closure_top_is_univ (B := B) ▸ (hν ⊤).trans_lt ENNReal.ofReal_lt_top⟩,
    fun b => by rw [measureReal_def, hν, ENNReal.toReal_ofReal (boolean_component_weight b)]⟩

variable {ι} (inj : Function.Injective ι) {ν : Measure (prime_ideals B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (basic_open_set b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem ae_eq_implies_eq_boolean_lattice_measure_representation_3 {a b : B} (h : basic_open_set a =ᵐ[ν] basic_open_set b) : a = b := by
  have key : ∀ {a b : B}, ν (basic_open_set a \ basic_open_set b) = 0 → a ≤ b := fun {a b} h0 => by
    refine sdiff_eq_bot_iff.1 (inj ((valued_complete_lattice.nonpositive_implies_bot (le_of_eq ?_)).trans
      (BotHomClass.map_bot ι).symm))
    rw [← hν, upward_closure_sdiff_is_sdiff, measureReal_def, h0, ENNReal.toReal_zero]
  obtain ⟨h1, h2⟩ := ae_eq_set.1 h
  exact le_antisymm (key h1) (key h2)

theorem measurable_set_approximated (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n))
    {E : Set (prime_ideals B)} (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] basic_open_set b := by
  refine MeasurableSpace.generateFrom_induction (range basic_open_set)
    (fun E _ => ∃ b, E =ᵐ[ν] basic_open_set b) (fun _ ⟨b, hb⟩ _ => ⟨b, .of_eq hb.symm⟩)
    ⟨⊥, .of_eq upward_closure_bot_is_empty.symm⟩ (fun _ _ ⟨b, hb⟩ => ⟨bᶜ, upward_closure_compl_is_compl b ▸ hb.compl⟩)
    (fun s _ ih => ?_) E hE
  choose b hb using ih
  have hsub : ∀ n, basic_open_set (partialSups b n) ⊆ ⋃ i, basic_open_set (b i) := fun n I hI => by
    have h := mt (partialSups_iff_forall (· ∈ I.1) Order.Ideal.sup_mem_iff).2 hI
    push Not at h
    exact mem_iUnion.2 (h.imp fun _ h => h.2)
  obtain ⟨c, hc⟩ := closed (partialSups b) (partialSups b).monotone
  have hle : ∀ n, partialSups b n ≤ c := fun n => inf_eq_left.1 (inj (by
    rw [InfHomClass.map_inf, hc, inf_eq_left]
    exact le_iSup (fun k => ι (partialSups b k)) n))
  have hlim : Tendsto (fun n => ν.real (basic_open_set (partialSups b n))) atTop
      (𝓝 (ν.real (basic_open_set c))) := by
    simpa only [hν, hc] using valued_complete_lattice.monotone_val_tendsto_iSup (a := fun n => ι (partialSups b n))
      ((OrderHomClass.mono ι).comp (partialSups b).monotone)
  refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans (ae_eq_of_subset_of_measure_ge
    (iUnion_subset fun i => upward_closure_monotone ((le_partialSups b i).trans (hle i))) ?_
    (MeasurableSet.iUnion fun i => image_is_measurable _).nullMeasurableSet
    (measure_ne_top _ _))⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
    (le_of_tendsto' hlim fun n => measureReal_mono (hsub n))

omit hν in
theorem cell_decomposition_exists_boolean_lattice_measure_representation (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : measure_cell_structure (prime_ideals B) L, (∀ b, C.cell (basic_open_set b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, hfin, hν⟩ := finite_measure_extension ι
  let g : Set (prime_ideals B) → B := fun E => Classical.epsilon fun b => E =ᵐ[ν] basic_open_set b
  have hg : ∀ {E b}, E =ᵐ[ν] basic_open_set b → g E = b := fun {E b} h =>
    ae_eq_implies_eq_boolean_lattice_measure_representation_3 inj hν
      ((Classical.epsilon_spec (p := fun b => E =ᵐ[ν] basic_open_set b) ⟨b, h⟩).symm.trans h)
  have hrep : ∀ {E}, MeasurableSet E → E =ᵐ[ν] basic_open_set (g E) := fun hE =>
    Classical.epsilon_spec (measurable_set_approximated inj hν closed hE)
  refine ⟨⟨ν, hfin, fun E => ι (g E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_,
    fun E hE => by rw [measureReal_congr (hrep hE), hν]⟩,
    fun b => congrArg ι (hg (E := basic_open_set b) .rfl), fun E => ⟨g E, rfl⟩⟩
  · rw [hg (b := ⊤) (.of_eq upward_closure_top_is_univ.symm), TopHomClass.map_top]
  · rw [hg (((hrep hE).inter (hrep hF)).trans (.of_eq (upward_closure_inf_is_inter _ _).symm)), InfHomClass.map_inf]
  · rw [hg (((hrep hE).union (hrep hF)).trans (.of_eq (upward_closure_sup_is_union _ _).symm)), SupHomClass.map_sup]
end Cells

end entropy_decomposition_determinant.boolean_lattice_measure_representation
