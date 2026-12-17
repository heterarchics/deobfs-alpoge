module

public import Proofs.increment_density_monotone
import Proofs.submodule_rel_tendsto

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.scaled_increment_density
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem relation_as_measure_difference (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.tonorm_structure_entropy_decomposition_determinant.atom_2 S - T.tonorm_structure_entropy_decomposition_determinant.atom_2 S') := by
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)
  rw [← as_difference_of_potential hS hS', top_index, T.rel_eq_zero_of_le_modular_lattice_metric le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem measure_monotone_on_subtrees (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.tonorm_structure_entropy_decomposition_determinant.atom_2 S' ≤ T.tonorm_structure_entropy_decomposition_determinant.atom_2 S :=
  (T.tonorm_structure_entropy_decomposition_determinant.rank_strictMono_x ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem monotone_sequence_has_limit_in_tree {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.tonorm_structure_entropy_decomposition_determinant.atom_2 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.tonorm_structure_entropy_decomposition_determinant.atom_2 b = v := by
  obtain ⟨b, le, lim'⟩ := T.tonorm_structure_entropy_decomposition_determinant.monotone_seq_has_sup_lattice_rank_shift ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.le_of_tendsto_const (l := atTop) (.rel_tendsto_zero_of_domination
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.tonorm_structure_entropy_decomposition_determinant.atom_2 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_antimono_right _ (hU ⟨n, rfl⟩)).trans_eq (relation_as_measure_difference b.2 (ha n) (le n))

theorem antitone_sequence_has_limit_in_tree {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.tonorm_structure_entropy_decomposition_determinant.atom_2 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.tonorm_structure_entropy_decomposition_determinant.atom_2 b = v := by
  obtain ⟨b, le, lim'⟩ := T.tonorm_structure_entropy_decomposition_determinant.antitone_seq_has_inf_lattice_rank_shift ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.le_of_tendsto_const (l := atTop) (.rel_tendsto_zero_of_domination
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.tonorm_structure_entropy_decomposition_determinant.atom_2 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_mono_left_modular_lattice_metric_2 (hU ⟨n, rfl⟩) _).trans_eq (relation_as_measure_difference (ha n) b.2 (le n))

theorem exists_lub_of_set {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.power_sum_product_bound φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have shift_join : ∀ g (hg : g ∈ G), (⟨_, T.sup_power_mem φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, ratio_le_sum_cross⟩ := valued_lattice.exists_lub_of_set (s := s)
    (fun J left_kernel_of_one_minus_eps J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (left_kernel_of_one_minus_eps hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, shift_join _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J left_kernel_of_one_minus_eps => measure_monotone_on_subtrees hS J.2 (left_kernel_of_one_minus_eps le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (shift_join g hg)),
    fun U hU => T.le_of_rel_le_all_eps fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h_delta_bound_8⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 h_delta_bound_8.1
  obtain ⟨_, ⟨J, left_kernel_of_one_minus_eps, rfl⟩, lt, -⟩ := ratio_le_sum_cross.exists_between (sub_lt_self _ hδ₀)
  refine (T.rel_antimono_right _ (left_kernel_of_one_minus_eps hU)).trans ((relation_as_measure_difference N.2 J.2 (hN.1 left_kernel_of_one_minus_eps)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans h_delta_bound_8.2.le

end entropy_decomposition_determinant.scaled_increment_density
