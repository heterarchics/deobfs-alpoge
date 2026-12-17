module

public import Proofs.complementary_pair_lattice

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.boolean_lattice_measure_representation
variable {L : Type*} [valued_complete_lattice L]

theorem step_infimum_of_increasing_sequence_below (x : step_function_structure_entropy_decomposition_determinant L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem step_supremum_of_decreasing_sequence_above (x : step_function_structure_entropy_decomposition_determinant L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem step_infimum_over_rationals_below (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem step_infimum_over_naturals_is_bottom (x : step_function_structure_entropy_decomposition_determinant L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem step_supremum_over_neg_naturals_is_top (x : step_function_structure_entropy_decomposition_determinant L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem step_value_in_sublattice {K : Sublattice L} (closed : valued_lattice.epsilon_closure (K : Set L) ⊆ K) {x x' : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (step_bound_transfer : ∀ S ∈ K, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S) (a : ℝ) :
    x.step a ∈ complement_projection_sublattice K := by
  have dense : Dense {t | 0 < x.C_measure_equals {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← step_infimum_of_increasing_sequence_below x (fun n => (mem n).1) lim]
  refine inf_mem_span_lattice_of_antitone closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.C_measure_equals {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.ker_range_is_compl null, fun S hS => (h.stab_iff_stabilizes_all_pi S).1 (step_bound_transfer S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : measure_cell_structure Ω L)

theorem cell_of_countable_intersection {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.cell_countable_inter fun n => hE _, ← he.iInf_comp]

theorem cell_eq_bot_implies_measure_zero {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.cell_measure_eq E hE, h, valued_complete_lattice.val_bot])

theorem compl_cells_are_complementary {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := cell_eq_bot_implies_measure_zero C (hE.inter hF) (by rw [C.cell_inter_inf E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := cell_eq_bot_implies_measure_zero C (hE.union hF).compl (by
    have c := C.cell_complement_isCompl (hE.union hF)
    rw [C.cell_additive E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.cell_monotone_ae hF hE.compl ?_).antisymm (C.cell_monotone_ae hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem exists_measurable_ereal_function_realizing_steps (x : step_function_structure_entropy_decomposition_determinant L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E lp_element_measurable cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (lp_element_measurable q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← step_infimum_over_rationals_below]
  simp only [← cell]
  rw [← cell_of_countable_intersection C fun q : {q : ℚ // (q : ℝ) < a} => lp_element_measurable q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem bracketing_existence_bound (x : step_function_structure_entropy_decomposition_determinant L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, lp_element_measurable, cell⟩ := exists_measurable_ereal_function_realizing_steps C x hx
  have measurable_le_set : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const lp_element_measurable
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    cell_eq_bot_implies_measure_zero C (.iInter fun n => measurable_le_set n) (by
      simp only [C.cell_countable_inter fun n : ℕ => measurable_le_set n, cell, step_infimum_over_naturals_is_bottom])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    cell_eq_bot_implies_measure_zero C (MeasurableSet.iUnion fun n : ℕ => measurable_le_set (-n)).compl (by
      have c := C.cell_complement_isCompl (MeasurableSet.iUnion fun n : ℕ => measurable_le_set (-n))
      simp only [C.cell_countable_union fun n : ℕ => measurable_le_set (-n), cell, step_supremum_over_neg_naturals_is_top] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, lp_element_measurable.ereal_toReal, fun a => ?_⟩
  have h_measurable_set_2 : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const lp_element_measurable.ereal_toReal
  rw [← cell]
  refine (C.cell_monotone_ae h_measurable_set_2 (measurable_le_set a) ?_).antisymm (C.cell_monotone_ae (measurable_le_set a) h_measurable_set_2 ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem negation_preserves_step_realization {x x' : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (lp_element_measurable : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have measurable_le_set : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const lp_element_measurable
  have compl := (h.symm.neg_relation_step_sup_compl a).symm
  rw [← step_supremum_of_decreasing_sequence_above x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.cell_countable_union measurable_le_set] at compl
  rw [← e, compl_cells_are_complementary C (.iUnion measurable_le_set) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem pairing_extension {J : Type} {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x') :
    ∃ C : measure_cell_structure (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x j) (x' j) S) → C.is_orthogonal_at_level S := by
  have energy_vector := fun j => (h.H_dominates_image j).mirror_set_closure_properties
  let K : Sublattice L :=
    { carrier := {S | ∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (energy_vector j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (energy_vector j).2.2.2.1 (hS j) (hT j) }
  have closed : valued_lattice.epsilon_closure (K : Set L) ⊆ K := fun S hS j =>
    (energy_vector j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.step_bound_transfer i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.step_bound_transfer i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := lattice_representation_via_measurable_cells (K := K) (fun j => (energy_vector j).1) (fun j => (energy_vector j).2.1) closed
  have step := fun j a => cells _ (step_value_in_sublattice closed (h.H_dominates_image j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have chain_backward_step_eq_level_set := fun j a =>
    cells _ (step_value_in_sublattice closed (h.H_dominates_image j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f lp_element_measurable cell using fun j => bracketing_existence_bound C (x j) (step j)
  exact ⟨C.reindex_T (fun ω j => f j ω) (Measurable.of_eval lp_element_measurable),
    fun j a => ⟨cell j a, negation_preserves_step_realization C (h.H_dominates_image j) (chain_backward_step_eq_level_set j) (lp_element_measurable j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval lp_element_measurable hE)⟩

end entropy_decomposition_determinant.boolean_lattice_measure_representation
