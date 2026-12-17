module

public import Proofs.height_limit_bound
public import Proofs.group_action_on_subspaces

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem valued_lattice.lub_approximation {L : Type*} [Lattice L] [valued_lattice L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, boolean_component_weight⟩ :=
    submodule_set_has_lub dir ne ⟨val x, forall_mem_image.2 fun _ hn => val_monotone_orthogonal_pair_lattice_steps_3 (h.1 hn)⟩
  obtain rfl := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := boolean_component_weight.exists_between (sub_lt_self (val b) hε)
  exact ⟨n, hn, by linarith⟩

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation}

structure filter_structure_shift_lift_convexity (T : ring_like_structure_on_relation) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.main_estimates_and_descent n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  nat_poly_bound_growth_bound_predicates : ∀ n ∈ P, ∀ ϑ, T.nat_poly_bound_growth_bound_predicates ϑ n ∈ P
  ne : P.Nonempty

theorem zero_in_level_set : T.o ∈ T.L Unit := sub_pow_unit_eq_id T.o ▸ T.o_in_C_unit Unit
theorem zero_in_cone : T.o ∈ T.C Unit := T.pointwise_bound Unit zero_in_level_set

theorem main_estimates_and_descent.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.main_estimates_and_descent n φ) (le : φ ≤ φ') :
    T.main_estimates_and_descent n φ' :=
  ⟨(antitone_in_time le zero_in_cone).trans h.1, h.2.trans (antitone_in_time (neg_le_neg le) zero_in_cone)⟩

theorem rel_toReal_eq_diff {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι)
    (hS' : S' ∈ T.L ι) (h : S' ≤ S) :
    (T.rel S S').toReal = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S' := by
  rw [admissible_lattice_structure_entropy_decomposition_determinant_3.height_diff_eq_rel_diff_unfolded (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) (⟨S, hS⟩ : T.L ι) ⟨S', hS'⟩, T.rel_zero_of_le h,
    ENNReal.toReal_zero, sub_zero]

theorem shift_pt_simp (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.nat_poly_bound_growth_bound_predicates (-s) x.pt.1 := by
  rw [T.h_power_shift, neg_neg]; rfl

theorem group_action_on_matroid.lub_preserved_under_group_action {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) (g : Γ) {I ι : Type} [Fintype ι]
    {f : I → T.Sub ι} {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι)
    (h : IsLUB (Set.range f) n) (h' : IsLUB (Set.range fun i => a.app g (f i)) n') :
    n' = a.app g n := by
  have hm := a.mem g⁻¹ n' hn'
  refine le_antisymm (h'.2 (forall_mem_range.2 fun i => (a.iff_not_succ g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  have up : n ≤ a.app g⁻¹ n' := h.2 <| forall_mem_range.2 fun i => by
    rw [← a.iff_not_succ g (hf i) hm, a.group_action_right_inverse g hn']; exact h'.1 ⟨i, rfl⟩
  exact ((a.iff_not_succ g hn hm).2 up).trans_eq (a.group_action_right_inverse g hn')

namespace filter_structure_shift_lift_convexity
variable {P : Set (T.Sub Unit)} (h : T.filter_structure_shift_lift_convexity P)
include h

private theorem exists_zero_coordinate {n : T.Sub Unit} (hn : n ∈ P) : ∃ x : T.X, x.pt.1 = n :=
  let ⟨_, hb⟩ := h.bdd n hn
  maximal_ideal_quotient (h.mem n hn) hb

theorem mem_closure_of_lub_condition {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.nat_poly_bound_growth_bound_predicates (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, hn₀, h_subfield_le⟩ := ne
  obtain ⟨ψ, hψ⟩ := h.bdd n₀ hn₀
  set D : Set (T.L Unit) := {m | m.1 ∈ P ∧ m ≤ x.pt}
  have dir : DirectedOn (· ≤ ·) D := fun m hm m' hm' =>
    ⟨m ⊔ m', ⟨h.sup _ hm.1 _ hm'.1, sup_le hm.2 hm'.2⟩, le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := ⟨fun _ hm => hm.2, fun b hb =>
    lub b fun n hn le => hb (a := ⟨n, h.mem n hn⟩) ⟨hn, le⟩⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hR : 0 < |φ| + |ψ| + 1 := by positivity
  set R := |φ| + |ψ| + 1
  have bdd : ∀ z : T.X, n₀ ≤ z.pt.1 → z.pt.1 ≤ x.pt.1 → T.main_estimates_and_descent z.pt.1 R := fun z lo hi =>
    ⟨(hψ.mono (by linarith [le_abs_self ψ, abs_nonneg φ])).1.trans lo,
      (hi.trans hφ).trans (antitone_in_time (by linarith [le_abs_self φ, abs_nonneg ψ]) zero_in_cone)⟩
  obtain ⟨m, hm, lt⟩ := valued_lattice.lub_approximation dir ⟨⟨n₀, h.mem n₀ hn₀⟩, hn₀, h_subfield_le⟩ isLUB
    (div_pos (pow_pos hε 2) (mul_pos four_pos hR))
  obtain ⟨y, hy⟩ := h.exists_zero_coordinate (h.sup _ hm.1 _ hn₀)
  have le : y.pt.1 ≤ x.pt.1 := hy ▸ sup_le hm.2 h_subfield_le
  have sq := distance_squared_bound_shift_lift_convexity x y (bdd x h_subfield_le le_rfl) (bdd y (hy ▸ le_sup_right) le)
  rw [rel_toReal_eq_diff x.pt.2 y.pt.2 le, T.rel_zero_of_le le, ENNReal.toReal_zero, add_zero] at sq
  have my := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (show m ≤ y.pt from show m.1 ≤ y.pt.1 from hy ▸ le_sup_left)
  change _ ≤ 4 * R * (val x.pt - val y.pt) at sq
  have e : 4 * R * (ε ^ 2 / (4 * R)) = ε ^ 2 := by field_simp
  refine ⟨y, show y.pt.1 ∈ P from hy ▸ h.sup _ hm.1 _ hn₀,
    (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  nlinarith

theorem convex_comb_in_closure {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : to_transfer_data x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := chain_of_boxes.convex_combination_is_lub x x' hτ
  have term : ∀ s, (shifted_valued_lattice.shift (τ * s) x.pt ⊓ shifted_valued_lattice.shift (-(1 - τ) * s) x'.pt).1 ∈ P :=
    fun s => h.inf _ (shift_pt_simp (τ * s) x ▸ h.nat_poly_bound_growth_bound_predicates _ hx _) _
      (shift_pt_simp (-(1 - τ) * s) x' ▸ h.nat_poly_bound_growth_bound_predicates _ hx' _)
  have down : ∀ (z : T.X) {s : ℝ}, s ≤ 0 → shifted_valued_lattice.shift s z.pt ≤ z.pt := fun z s hs =>
    (z.filter_point_shift_monotone hs).trans_eq (shifted_valued_lattice.shift_zero_eq_id_lattice_rank_shift_3 _)
  have up : (to_transfer_data x x' τ).pt ≤ x.pt ⊔ x'.pt := lub.2 <| forall_mem_range.2 fun s => by
    rcases le_total 0 s with hs | hs
    · exact inf_le_right.trans ((down x' (by nlinarith [hτ.2])).trans le_sup_right)
    · exact inf_le_left.trans ((down x (by nlinarith [hτ.1])).trans le_sup_left)
  have hM : (to_transfer_data x x' τ).pt.1 ≤ T.nat_poly_bound_growth_bound_predicates (-max φ φ') T.o :=
    (show _ ≤ x.pt.1 ⊔ x'.pt.1 from up).trans <|
      sup_le (hφ.mono (le_max_left _ _)).2 (hφ'.mono (le_max_right _ _)).2
  exact h.mem_closure_of_lub_condition hM ⟨_, term 0, lub.1 ⟨0, rfl⟩⟩
    fun b hb => lub.2 (forall_mem_range.2 fun s => hb _ (term s) (lub.1 ⟨s, rfl⟩))

theorem closure_is_closed_x : closed_convex_nonempty (closure {x : T.X | x.pt.1 ∈ P}) where
  closed := isClosed_closure
  convex y hy y' hy' τ hτ := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨z, hz, mk_derivative_from_leibniz⟩ := Metric.mem_closure_iff.1 hy (ε / 3) (by positivity)
    obtain ⟨z', hz', h_dist_bound_10⟩ := Metric.mem_closure_iff.1 hy' (ε / 3) (by positivity)
    obtain ⟨w, hw, downward_map⟩ :=
      Metric.mem_closure_iff.1 (h.convex_comb_in_closure hz hz' hτ) (ε / 3) (by positivity)
    refine ⟨w, hw, (dist_triangle _ (to_transfer_data z z' τ) _).trans_lt ?_⟩
    have := geodesic_convexity_inequality_convex_geometry_busemann_2 y y' z z' hτ
    have a₁ := mul_le_mul_of_nonneg_left mk_derivative_from_leibniz.le (sub_nonneg.2 hτ.2)
    have a₂ := mul_le_mul_of_nonneg_left h_dist_bound_10.le hτ.1
    linarith
  ne := let ⟨y, hy⟩ := h.exists_zero_coordinate h.ne.some_mem
    ⟨y, subset_closure (show y.pt.1 ∈ P from hy ▸ h.ne.some_mem)⟩

theorem zero_coord_preserved_in_closure {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P})
    (h0 : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 x'.pt.1 = 0} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.1 hx ε hε
  have rank : shifted_valued_lattice.rank (T.L Unit) = 1 := Nat.cast_one
  have atom_2 := chain_of_boxes.height_shift_all_s (-y.atom_2) y
  have sq := chain_of_boxes.dist_shift_quadratic_expansion (-y.atom_2) y x
  rw [rank, mul_one, add_neg_cancel] at atom_2
  rw [rank, show x.atom_2 = 0 from h0, dist_comm, dist_comm y x] at sq
  refine ⟨y.shift (-y.atom_2), ⟨(shift_pt_simp _ y ▸ h.nat_poly_bound_growth_bound_predicates _ hy _ :), atom_2⟩, ?_⟩
  nlinarith [dist_nonneg (x := x) (y := y.shift (-y.atom_2)), dist_nonneg (x := x) (y := y)]

end filter_structure_shift_lift_convexity

end ring_like_structure_on_relation
end entropy_decomposition_determinant
