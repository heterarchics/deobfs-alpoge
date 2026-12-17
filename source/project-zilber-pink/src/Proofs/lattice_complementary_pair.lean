module

public import Proofs.boolean_prime_ideals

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

private theorem val_additive_on_disjoint {a b : L} (h : Disjoint a b) : val (a ⊔ b) = val a + val b := by
  have := valued_lattice.val_add_modular a b
  rwa [h.eq_bot, valued_complete_lattice.val_bot, add_zero] at this

private theorem closed_set_contains_limit (closed : valued_lattice.definable_x (K : Set L) ⊆ K) {a : ℕ → L} {b : L}
    (ha : ∀ n, a n ∈ K) (hd : ∀ n, valued_lattice.D1_lt_d b (a n) ≤ |val (a n) - val b|)
    (t : Tendsto (fun n => val (a n)) atTop (𝓝 (val b))) : b ∈ K :=
  closed fun ε hε =>
    let ⟨n, hn⟩ := Metric.tendsto_atTop.1 t ε hε
    ⟨a n, ha n, (hd n).trans_lt (hn n le_rfl)⟩

theorem splitting_criterion_via_valuation {S e e' : L} (h : Disjoint e e') :
    S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  rw [← val_additive_on_disjoint (h.mono inf_le_right inf_le_right)]
  exact ⟨fun h' => h' ▸ rfl, fun h' =>
    (valued_lattice.antisymmetry_of_val (sup_le inf_le_left inf_le_left) h'.le).symm⟩

namespace complementary_pair
variable {e e' f f' : L}

theorem symm (h : complementary_pair K e e') : complementary_pair K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : complementary_pair K ⊤ ⊥ :=
  ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem separation_implies_disjoint_upper_bound (h : complementary_pair K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' :=
  (h.cut S hS).le.trans (sup_le (d.eq_bot.trans_le bot_le) inf_le_right)

theorem complement_uniqueness_under_separation (h : complementary_pair K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine valued_lattice.antisymmetry_of_val (h.separation_implies_disjoint_upper_bound hf c.disjoint.symm) ?_
  have := congrArg val (c.sup_eq_top.trans h.isCompl.sup_eq_top.symm)
  rw [val_additive_on_disjoint c.disjoint, val_additive_on_disjoint h.isCompl.disjoint] at this
  linarith

theorem mono_order (h : complementary_pair K e e') (g : complementary_pair K f f') (le : e ≤ f) : f' ≤ e' :=
  h.separation_implies_disjoint_upper_bound g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem meet_distributes_over_join_under_separation (h : complementary_pair K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) :
    (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  conv_lhs => rw [h.cut S hS, h.cut T hT, sup_sup_sup_comm]
  rw [sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem good_map_inter (h : complementary_pair K e e') (g : complementary_pair K f f') : complementary_pair K (e ⊓ f) (e' ⊔ f') := by
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem',
    ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩, fun S hS => ?_⟩
  · rw [inf_comm, ← inf_assoc, h.meet_distributes_over_join_under_separation h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq,
      inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · refine g.isCompl.sup_eq_top.ge.trans (sup_le ((h.cut f g.mem).le.trans ?_) ?_)
    · exact sup_le_sup (inf_comm f e).le (inf_le_right.trans le_sup_left)
    · exact le_sup_right.trans le_sup_right
  · refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = S ⊓ f ⊓ e ⊔ S ⊓ f ⊓ e' ⊔ S ⊓ f' := by
          rw [← h.cut _ (K.inf_mem hS g.mem), ← g.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup ((inf_assoc S f e).trans_le (inf_le_inf_left S (inf_comm f e).le))
          ((inf_le_inf_right e' inf_le_left).trans (inf_le_inf_left S le_sup_left)))
          (le_sup_of_le_right (inf_le_inf_left S le_sup_right))

theorem height_sup_le_bounded_arithmetic_instances_3 (h : complementary_pair K e e') (g : complementary_pair K f f') : complementary_pair K (e ⊔ f) (e' ⊓ f') :=
  (h.symm.good_map_inter g.symm).symm

theorem approx_relation_sups_infs (closed : valued_lattice.definable_x (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, complementary_pair K (e n) (e' n))
    (mono : Monotone e) : complementary_pair K (⨆ n, e n) (⨅ n, e' n) := by
  have anticomm_relation : Antitone e' := fun m n hmn => (h m).mono_order (h n) (mono hmn)
  have disjoint_spans_preserved : Disjoint (⨆ n, e n) (⨅ n, e' n) := by
    rw [disjoint_iff, inf_comm, valued_complete_lattice.inf_distrib_iSup_directed mono.directed_le, iSup_eq_bot]
    exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le e' n)).eq_bot
  refine ⟨closed_set_contains_limit closed (fun n => (h n).mem) (fun n => ?_) (valued_complete_lattice.monotone_val_tendsto_iSup mono),
    closed_set_contains_limit closed (fun n => (h n).mem') (fun n => ?_) (valued_complete_lattice.antitone_val_tendsto_iInf anticomm_relation),
    ⟨disjoint_spans_preserved, ?_⟩, fun S hS => (splitting_criterion_via_valuation disjoint_spans_preserved).2 <| tendsto_nhds_unique (l := atTop)
      (tendsto_const_nhds.congr fun n =>
        (splitting_criterion_via_valuation (h n).isCompl.disjoint).1 ((h n).cut S hS)) ?_⟩
  · rw [valued_lattice.dist_comm_modular_lattice_metric_3, valued_lattice.dist_of_le (le_iSup e n), abs_sub_comm]
    exact le_abs_self _
  · rw [valued_lattice.dist_of_le (iInf_le e' n)]
    exact le_abs_self _
  · rw [codisjoint_iff, valued_complete_lattice.sup_distrib_iInf_codirected anticomm_relation.directed_ge, iInf_eq_top]
    exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup e n)).eq_top
  · rw [valued_complete_lattice.inf_distrib_iSup_directed mono.directed_le, inf_iInf]
    exact (valued_complete_lattice.monotone_val_tendsto_iSup fun m n hmn => inf_le_inf_left S (mono hmn)).add
      (valued_complete_lattice.antitone_val_tendsto_iInf fun m n hmn => inf_le_inf_left S (anticomm_relation hmn))
end complementary_pair

def approx_sublattice (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', complementary_pair K e e'}
  supClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.height_sup_le_bounded_arithmetic_instances_3 hb⟩
  infClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.good_map_inter hb⟩

theorem approx_sublattice_antitone_inf (closed : valued_lattice.definable_x (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ approx_sublattice K)
    (anti : Antitone e) : ⨅ n, e n ∈ approx_sublattice K := by
  choose c hc using h
  exact ⟨_, (complementary_pair.approx_relation_sups_infs closed (fun n => (hc n).symm)
    fun m n hmn => (hc n).mono_order (hc m) (anti hmn)).symm⟩

theorem measurable_space_realization.{u} {L : Type u} [valued_complete_lattice L] {K : Sublattice L} (hb : ⊥ ∈ K)
    (ht : ⊤ ∈ K) (closed : valued_lattice.definable_x (K : Set L) ⊆ K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : measure_cell_structure Ω L),
      (∀ e ∈ approx_sublattice K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.is_orthogonal_at_level S := by
  let _ : BoundedOrder (approx_sublattice K) :=
    Subtype.boundedOrder ⟨⊤, (complementary_pair.top hb ht).symm⟩ ⟨⊥, complementary_pair.top hb ht⟩
  let _ : DistribLattice (approx_sublattice K) := DistribLattice.ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    exact ((inf_comm (a : L) _).trans (ha.meet_distributes_over_join_under_separation b.2.choose_spec.mem c.2.choose_spec.mem)).trans_le
      (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)
  let _ : ComplementedLattice (approx_sublattice K) := ⟨fun a => by
    obtain ⟨a', ha⟩ := a.2
    exact ⟨⟨a', a, ha.symm⟩, IsCompl.of_eq (Subtype.ext ha.isCompl.inf_eq_bot)
      (Subtype.ext ha.isCompl.sup_eq_top)⟩⟩
  let _ : BooleanAlgebra (approx_sublattice K) := DistribLattice.booleanAlgebraOfComplemented _
  let ι : BoundedLatticeHom (approx_sublattice K) L :=
    { toFun := Subtype.val, map_sup' := fun _ _ => rfl, map_inf' := fun _ _ => rfl,
      map_top' := rfl, map_bot' := rfl }
  obtain ⟨C, spectrum_map_comp_3, implication_chain_4⟩ := cell_decomposition_exists_boolean_lattice_measure_representation (ι := ι) Subtype.val_injective fun b hmono => by
    choose c hc using fun n => (b n).2
    exact ⟨⟨_, _, complementary_pair.approx_relation_sups_infs closed hc fun m n hmn => hmono hmn⟩, rfl⟩
  refine ⟨prime_ideals (approx_sublattice K), inferInstance, C,
    fun e he => ⟨basic_open_set (⟨e, he⟩ : approx_sublattice K), image_is_measurable _, spectrum_map_comp_3 _⟩, fun S hS E hE => ?_⟩
  obtain ⟨b, hb1⟩ := implication_chain_4 E
  obtain ⟨k_leq_R_bound, hb2⟩ := implication_chain_4 Eᶜ
  obtain ⟨b', center_eq_comap⟩ := b.2
  have hc := C.cell_complement_is_compl hE
  rw [hb1] at hc ⊢
  rw [center_eq_comap.complement_uniqueness_under_separation (hb2 ▸ k_leq_R_bound.2.choose_spec.mem) hc]
  exact center_eq_comap.cut S hS

end entropy_decomposition_determinant.boolean_lattice_measure_representation
