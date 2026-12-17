module

public import Proofs.lattice_complementary_pair

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.boolean_lattice_measure_representation
variable {L : Type*} [valued_complete_lattice L]

theorem step_continuous_at_limit (x : step_function_structure_entropy_decomposition_determinant L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a)
    (lim : Tendsto u atTop (𝓝 a)) : ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm ?_ (le_iInf fun n => x.anti (lt n).le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds hb)).exists
  exact (iInf_le _ n).trans (x.anti hn.le)

theorem step_sup_seq_above_limit (x : step_function_structure_entropy_decomposition_determinant L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n)
    (lim : Tendsto u atTop (𝓝 a)) : ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) ?_
  refine iSup₂_le fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hb)).exists
  exact (x.anti hn.le).trans (le_iSup (fun n => x.step (u n)) n)

theorem step_inf_rationals_below (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm ?_ (le_iInf fun q => x.anti q.2.le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn (show b < a from hb)
  exact (iInf_le _ ⟨q, hqa⟩).trans (x.anti hbq.le)

theorem step_nat_inf_is_bot (x : step_function_structure_entropy_decomposition_determinant L) : ⨅ n : ℕ, x.step n = ⊥ := by
  rw [eq_bot_iff, ← x.bot]
  exact le_iInf fun a => (iInf_le _ ⌈a⌉₊).trans (x.anti (Nat.le_ceil a))

theorem step_neg_nat_sup_is_top (x : step_function_structure_entropy_decomposition_determinant L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  rw [eq_top_iff, ← x.top]
  exact iSup_le fun a =>
    (x.anti (neg_le.1 (Nat.le_ceil (-a)))).trans (le_iSup (fun n : ℕ => x.step (-n)) _)

theorem step_mem_sublattice_closed {K : Sublattice L} (closed : valued_lattice.definable_x (K : Set L) ⊆ K) {x x' : step_function_structure_entropy_decomposition_determinant L}
    (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K)
    (transitive_via : ∀ S ∈ K, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S) (a : ℝ) : x.step a ∈ approx_sublattice K := by
  have hA : {t : ℝ | x.measure_m_equals_opaque_constant {t} ≠ 0}.Countable :=
    (Measure.countable_meas_level_set_pos measurable_id).mono fun _ => pos_iff_ne_zero.2
  obtain ⟨u, mono, hu, lim⟩ := (hA.dense_compl ℝ).exists_seq_strictMono_tendsto a
  rw [← step_continuous_at_limit x (fun n => (hu n).1) lim]
  refine approx_sublattice_antitone_inf closed (fun n => ?_) fun m n hmn => x.anti (mono.monotone hmn)
  have hn : x.measure_m_equals_opaque_constant {u n} = 0 := not_not.1 (hu n).2
  exact ⟨x'.step (-u n), hx _, hx' _, h.is_compl hn,
    fun S hS => (h.equality_characterization S).1 (transitive_via S hS) _ hn⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : measure_cell_structure Ω L)

theorem cell_inter_countable_iInf {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iInter_comp E, C.cell_inter_eq_iInf fun n => hE (f n)]
  exact hf.iInf_comp fun i => C.cell (E i)

theorem cell_bot_implies_measure_zero {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 := by
  have h0 : C.ν.real E = 0 := by rw [← C.cell_measure_eq E hE, h, valued_complete_lattice.val_bot]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0

theorem cell_compl_characterization {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have hc := C.cell_complement_is_compl hE
  have le : C.cell F ≤ C.cell Eᶜ := C.cell_monotone_ae_subset hF hE.compl <| ae_le_set.2 <| by
    rw [sdiff_compl]
    exact cell_bot_implies_measure_zero C (hF.inter hE) (by rw [C.cell_inter_inf _ _ hF hE, h.symm.inf_eq_bot])
  refine valued_lattice.antisymmetry_of_val le ?_
  linarith [h.sup_eq_top ▸ h.inf_eq_bot ▸ valued_lattice.val_add_modular (C.cell E) (C.cell F),
    hc.sup_eq_top ▸ hc.inf_eq_bot ▸ valued_lattice.val_add_modular (C.cell E) (C.cell Eᶜ)]

theorem exists_measurable_ereal_representing_step (x : step_function_structure_entropy_decomposition_determinant L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E hE h_ce_upper using fun q : ℚ => hx q
  let F : ℚ → Set Ω := fun q => ⋂ r : {r : ℚ // r ≤ q}, E r
  have h_measurable_3 : ∀ q, MeasurableSet (F q) := fun _ => .iInter fun r => hE r
  have hFc : ∀ q : ℚ, C.cell (F q) = x.step q := fun q => by
    have : Nonempty {r : ℚ // r ≤ q} := ⟨⟨q, le_rfl⟩⟩
    simp only [F, cell_inter_countable_iInf C fun r : {r : ℚ // r ≤ q} => hE r, h_ce_upper]
    exact le_antisymm (iInf_le_of_le ⟨q, le_rfl⟩ le_rfl)
      (le_iInf fun r => x.anti (by exact_mod_cast r.2))
  let g : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ F q then ((q : ℝ) : EReal) else ⊥
  have h_set_eq_singleton : ∀ a : ℝ, {ω | (a : EReal) ≤ g ω} = ⋂ p : {p : ℚ // (p : ℝ) < a}, F p := fun a => by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h p => ?_, fun h => not_lt.1 fun hlt => ?_⟩
    · obtain ⟨q, hq⟩ := lt_iSup_iff.1 ((EReal.coe_lt_coe_iff.2 p.2).trans_le h)
      split_ifs at hq with hω
      exacts [mem_iInter.2 fun r => mem_iInter.1 hω ⟨r, r.2.trans (by exact_mod_cast hq.le)⟩,
        absurd hq not_lt_bot]
    · obtain ⟨p, hp1, hp2⟩ := EReal.lt_iff_exists_rat_btwn.1 hlt
      exact lt_irrefl _ (hp1.trans_le (le_iSup_of_le p (by simp [h ⟨p, by exact_mod_cast hp2⟩])))
  refine ⟨g, .iSup fun q => .ite (h_measurable_3 q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {p : ℚ // (p : ℝ) < a} := nonempty_subtype.2 (exists_rat_lt a)
  simp only [h_set_eq_singleton a, cell_inter_countable_iInf C fun p : {p : ℚ // (p : ℝ) < a} => h_measurable_3 p, hFc,
    step_inf_rationals_below]

theorem existence_approximate_bound (x : step_function_structure_entropy_decomposition_determinant L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, hg, alg_elem_in_bot_over_alg_closed⟩ := exists_measurable_ereal_representing_step C x hx
  have hm : ∀ c : ℝ, MeasurableSet {ω | (c : EReal) ≤ g ω} := fun c =>
    measurableSet_le measurable_const hg
  have hT : MeasurableSet {ω | g ω = ⊤} := hg (measurableSet_singleton _)
  have hB : MeasurableSet {ω | g ω = ⊥} := hg (measurableSet_singleton _)
  have htop : C.cell {ω | g ω = ⊤} = ⊥ := by
    rw [eq_bot_iff, ← step_nat_inf_is_bot x]
    exact le_iInf fun n => (alg_elem_in_bot_over_alg_closed n).le.trans' <|
      C.cell_monotone_ae_subset hT (hm n) (.of_forall fun ω (h : g ω = ⊤) => show _ ≤ g ω from h ▸ le_top)
  have hbot : C.cell {ω | g ω = ⊥} = ⊥ := by
    have hU := C.cell_union_eq_iSup fun n : ℕ => hm (-n)
    simp only [alg_elem_in_bot_over_alg_closed, step_neg_nat_sup_is_top] at hU
    rw [← inf_top_eq (C.cell _), ← hU, ← C.cell_inter_inf _ _ hB (.iUnion fun n => hm _),
      ← C.cell_empty_is_bot]
    congr 1
    simp +contextual [Set.ext_iff, EReal.natCast_ne_top]
  have ae : ∀ᵐ ω ∂C.ν, g ω ≠ ⊤ ∧ g ω ≠ ⊥ :=
    (measure_eq_zero_iff_ae_notMem.1 (cell_bot_implies_measure_zero C hT htop)).and
      (measure_eq_zero_iff_ae_notMem.1 (cell_bot_implies_measure_zero C hB hbot))
  refine ⟨fun ω => (g ω).toReal, hg.ereal_toReal, fun a => ?_⟩
  have e : {ω | a ≤ (g ω).toReal} =ᵐ[C.ν] {ω | (a : EReal) ≤ g ω} :=
    (ae.mono fun ω h => by simp [← EReal.coe_le_coe_iff, EReal.coe_toReal h.1 h.2]).set_eq
  have hm' : MeasurableSet {ω | a ≤ (g ω).toReal} :=
    measurableSet_le measurable_const hg.ereal_toReal
  exact alg_elem_in_bot_over_alg_closed a ▸ (C.cell_monotone_ae_subset hm' (hm a) e.le).antisymm (C.cell_monotone_ae_subset (hm a) hm' e.symm.le)

theorem neg_function_realizes_dual_step {x x' : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x')
    (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (measurable_coe_x : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, h_ce_upper⟩ := hx' a
  obtain ⟨v, -, boolean_component_weight, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hv' : ∀ n, MeasurableSet {ω | v n ≤ f ω} := fun n => measurableSet_le measurable_const measurable_coe_x
  have hU : ⋃ n, {ω | v n ≤ f ω} = {ω | a ≤ -f ω}ᶜ := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_le]
    rw [neg_lt]
    exact ⟨fun ⟨n, hn⟩ => (boolean_component_weight n).trans_le hn,
      fun hω => (lim.eventually (gt_mem_nhds hω)).exists.imp fun _ => le_of_lt⟩
  have hc : IsCompl (C.cell (⋃ n, {ω | v n ≤ f ω})) (C.cell E) := by
    rw [C.cell_union_eq_iSup hv', h_ce_upper]
    simpa [cell, step_sup_seq_above_limit x boolean_component_weight lim] using (h.symm.neg_relation_step_sup_compl a).symm
  rw [← h_ce_upper, cell_compl_characterization C (.iUnion hv') hE hc, hU, compl_compl]
end Cells

private def pointwise_compatible_sublattice {J : Type} {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x') : Sublattice L where
  carrier := {S | ∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x j) (x' j) S}
  supClosed' _ hS _ hT j := (h.weight_inverse_exists j).sublattice_structure.2.2.1 (hS j) (hT j)
  infClosed' _ hS _ hT j := (h.weight_inverse_exists j).sublattice_structure.2.2.2.1 (hS j) (hT j)

theorem exists_C {J : Type} {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x') :
    ∃ C : measure_cell_structure (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧
      C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x j) (x' j) S) → C.is_orthogonal_at_level S := by
  let K := pointwise_compatible_sublattice h
  have closed : valued_lattice.definable_x (K : Set L) ⊆ K := fun S hS j =>
    (h.weight_inverse_exists j).sublattice_structure.2.2.2.2 fun ε hε => by
      obtain ⟨T, hT, hd⟩ := hS ε hε
      exact ⟨T, hT j, hd⟩
  obtain ⟨Ω, _, C, hcell, h_weyl_norm⟩ := measurable_space_realization (K := K)
    (fun j => (h.weight_inverse_exists j).sublattice_structure.1) (fun j => (h.weight_inverse_exists j).sublattice_structure.2.1) closed
  have reduce_polynomial_identity_to_S : ∀ j a, (x j).step a ∈ approx_sublattice K := fun j =>
    step_mem_sublattice_closed closed (h.weight_inverse_exists j) (fun b i => (h.transitive_via i j).1 b) (fun b i => (h.transitive_via i j).2 b)
      fun S hS => hS j
  have h_index_bound_2 : ∀ j a, (x' j).step a ∈ approx_sublattice K := fun j =>
    step_mem_sublattice_closed closed (h.weight_inverse_exists j).symm (fun b i => (h.transitive_via i j).2 b)
      (fun b i => (h.transitive_via i j).1 b) fun S hS => (hS j).symm
  choose f hf hfc using fun j => existence_approximate_bound C (x j) fun a => hcell _ (reduce_polynomial_identity_to_S j a)
  have hπ : Measurable fun ω j => f j ω := measurable_pi_iff.2 hf
  refine ⟨C.preimage_2 _ hπ, fun j a => ⟨hfc j a, neg_function_realizes_dual_step C (h.weight_inverse_exists j)
    (fun b => hcell _ (h_index_bound_2 j b)) (hf j) (hfc j) a⟩, fun S hS E hE => h_weyl_norm S hS _ (hπ hE)⟩

end entropy_decomposition_determinant.boolean_lattice_measure_representation
