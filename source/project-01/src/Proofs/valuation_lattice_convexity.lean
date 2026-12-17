module

public import Proofs.ball_limit_convexity
public import Proofs.group_action_subspaces

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem valued_lattice.lub_approximation_in_lattice {L : Type*} [Lattice L] [valued_lattice L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, ratio_le_sum_cross⟩ := valued_lattice.exists_lub_of_set dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => valued_lattice.val_monotone_modular_lattice_metric_2 (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := ratio_le_sum_cross.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation}

structure filter_structure_shift_lift_convexity (T : ring_like_structure_on_relation) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.bounded_height_number_field_conditions n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  power_sum_product_bound : ∀ n ∈ P, ∀ ϑ, T.power_sum_product_bound ϑ n ∈ P
  ne : P.Nonempty

theorem zero_in_level_set : T.o ∈ T.L Unit := sub_pow_unit_eq_id T.o ▸ T.T_o_in_C_unit Unit
theorem zero_in_cone : T.o ∈ T.C Unit := T.pointwise_bound Unit zero_in_level_set

theorem bounded_height_number_field_conditions.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.bounded_height_number_field_conditions n φ) (le : φ ≤ φ') : T.bounded_height_number_field_conditions n φ' :=
  ⟨(shift_antitone_in_t le zero_in_cone).trans h.1, h.2.trans (shift_antitone_in_t (neg_le_neg le) zero_in_cone)⟩

theorem rel_toReal_difference {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.tonorm_structure_entropy_decomposition_determinant.atom_2 S - T.tonorm_structure_entropy_decomposition_determinant.atom_2 S' := by
  rw [← as_difference_of_potential hS hS', top_index, T.rel_eq_zero_of_le_modular_lattice_metric h, ENNReal.toReal_zero, sub_zero]

theorem shift_pt_simp (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.power_sum_product_bound (-s) x.pt.1 := by
  rw [T.h_power_shift, neg_neg]
  rfl

theorem group_action_on_matroid.app_commutes_with_lub {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ) {I ι : Type} [Fintype ι] {f : I → T.Sub ι}
    {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι) (h : IsLUB (Set.range f) n)
    (h' : IsLUB (Set.range fun i => a.app g (f i)) n') : n' = a.app g n := by
  have back : a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.top_le_preimage_iff_mem g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.top_le_preimage_iff_mem g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.top_le_preimage_iff_mem g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)

namespace filter_structure_shift_lift_convexity
variable {P : Set (T.Sub Unit)} (h : T.filter_structure_shift_lift_convexity P)
include h

theorem pair_in_closure_of_relation {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.power_sum_product_bound (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, h_subfield_le⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, h_phi_le_psi, hψ, h_partition_cover⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.bounded_height_number_field_conditions n ψ := fun n h₁ h₂ =>
    ⟨(shift_antitone_in_t h_partition_cover zero_in_cone).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (shift_antitone_in_t (neg_le_neg hψ) zero_in_cone)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le h_subfield_le⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have discriminant_nonzero : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, h_subfield_le⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    valued_lattice.lub_approximation_in_lattice dir discriminant_nonzero isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := bounded_point_existence n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (dist_squared_bound_shift_lift_convexity x x' (bdd _ h_subfield_le le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.rel_eq_zero_of_le_modular_lattice_metric up, rel_toReal_difference x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem convex_combination_in_closure {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    holds_commutation_under_algebra_map x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := chain_of_boxes.inter_is_lub_of_shifts x x' hτ
  have mem : ∀ s : ℝ, (shifted_valued_lattice.shift (τ * s) x.pt ⊓ shifted_valued_lattice.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (shift_pt_simp (τ * s) x ▸ h.power_sum_product_bound _ hx _) _ (shift_pt_simp (-(1 - τ) * s) x' ▸ h.power_sum_product_bound _ hx' _)
  refine h.pair_in_closure_of_relation (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, eval_of_le_member_in_le _ zero_in_level_set⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.shift_point_monotone (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [shifted_valued_lattice.shift_zero_is_id] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.shift_point_monotone (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [shifted_valued_lattice.shift_zero_is_id] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem closure_of_P_is_closed : closed_convex_nonempty (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, h_seq_limit_4⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', h_seq_limit⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (geodesic_tendsto h_seq_limit_4 h_seq_limit tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.convex_combination_in_closure (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := bounded_point_existence (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem zero_level_preserved_in_closure {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.tonorm_structure_entropy_decomposition_determinant.atom_2 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.tonorm_structure_entropy_decomposition_determinant.atom_2 x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : shifted_valued_lattice.rank (T.L Unit) = 1 := Nat.cast_one
  have atom_2 : Tendsto (fun i => (a i).atom_2) atTop (𝓝 0) := h0 ▸ (chain_of_boxes.continuous_coupling_measure_entropy.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).atom_2)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using atom_2.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, chain_of_boxes.dist_shift_formula, rank]
    simp
  · exact (shift_pt_simp _ _ ▸ h.power_sum_product_bound _ (ha i) _ :)
  · change ((a i).shift (-(a i).atom_2)).atom_2 = 0
    rw [chain_of_boxes.shift_weight_add, rank, mul_one, add_neg_cancel]
end filter_structure_shift_lift_convexity

end ring_like_structure_on_relation
end entropy_decomposition_determinant
