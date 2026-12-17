module

public import Proofs.boolean_prime_spectrum

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.boolean_lattice_measure_representation
variable {L : Type*} [valued_complete_lattice L] {K : Sublattice L}

structure complementary_pair (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

theorem val_add_of_disjoint_compl {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := valued_lattice.val_add_lattice (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, valued_complete_lattice.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (valued_lattice.val_antisymm (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace complementary_pair
variable {e e' f f' : L}

theorem symm (h : complementary_pair K e e') : complementary_pair K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : complementary_pair K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem disjoint_le_complement (h : complementary_pair K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem complement_unique (h : complementary_pair K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine valued_lattice.val_antisymm (h.disjoint_le_complement hf c.disjoint.symm) ?_
  have h₁ := valued_lattice.val_add_lattice e f
  have h₂ := valued_lattice.val_add_lattice e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem P_monotone_decreasing (h : complementary_pair K e e') (g : complementary_pair K f f') (le : e ≤ f) : f' ≤ e' :=
  h.disjoint_le_complement g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem meet_sup_distributes (h : complementary_pair K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) : (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem combine_x (h : complementary_pair K e e') (g : complementary_pair K f f') : complementary_pair K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.meet_sup_distributes h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem sup_2 (h : complementary_pair K e e') (g : complementary_pair K f f') : complementary_pair K (e ⊔ f) (e' ⊓ f') := (h.symm.combine_x g.symm).symm

theorem complement_iSup_iInf (closed : valued_lattice.epsilon_closure (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, complementary_pair K (e n) (e' n))
    (mono : Monotone e) : complementary_pair K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).P_monotone_decreasing (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, valued_complete_lattice.inf_iSup_distrib mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [valued_complete_lattice.sup_iInf_distrib anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (val_add_of_disjoint_compl compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((valued_complete_lattice.val_monotone_tendsto_iSup mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.dist_eq_rank_sub (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((valued_complete_lattice.val_antitone_tendsto_iInf anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [valued_lattice.dist_eq_rank_sub (iInf_le e' n)]; linarith⟩
  · have up := valued_complete_lattice.val_monotone_tendsto_iSup (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := valued_complete_lattice.val_antitone_tendsto_iInf (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [valued_complete_lattice.inf_iSup_distrib mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (val_add_of_disjoint_compl (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end complementary_pair

def complement_projection_sublattice (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', complementary_pair K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.sup_2 g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.combine_x g⟩

theorem inf_mem_span_lattice_of_antitone (closed : valued_lattice.epsilon_closure (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ complement_projection_sublattice K)
    (anti : Antitone e) : ⨅ n, e n ∈ complement_projection_sublattice K := by
  choose e' he using h
  exact ⟨_, (complementary_pair.complement_iSup_iInf closed (fun n => (he n).symm) fun m n l => (he n).P_monotone_decreasing (he m) (anti l)).symm⟩

theorem lattice_representation_via_measurable_cells.{u} {L : Type u} [valued_complete_lattice L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : valued_lattice.epsilon_closure (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : measure_cell_structure Ω L),
      (∀ e ∈ complement_projection_sublattice K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.is_orthogonal_at_level S := by
  let _ : BoundedOrder (complement_projection_sublattice K) := Subtype.boundedOrder ⟨_, (complementary_pair.top hb ht).symm⟩ ⟨_, complementary_pair.top hb ht⟩
  let _ : DistribLattice (complement_projection_sublattice K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.meet_sup_distributes hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (complement_projection_sublattice K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (complement_projection_sublattice K)
  let ι : BoundedLatticeHom (complement_projection_sublattice K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := exists_cell_decomposition (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, complementary_pair.complement_iSup_iInf closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, sets_are_measurable (⟨e, he⟩ : complement_projection_sublattice K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.cell_complement_isCompl hE
  rw [h₁, h₂] at compl ⊢
  exact he.complement_unique hf.mem compl ▸ he.cut S hS

end entropy_decomposition_determinant.boolean_lattice_measure_representation
