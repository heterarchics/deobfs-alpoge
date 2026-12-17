module
public import Proofs.scaled_power_increment_density
import Proofs.submodule_relation_properties

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.scaled_increment_density
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_equals_potential_difference (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value S - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value S') := by
  rw [← as_degree_difference hS hS', ring_like_structure_on_relation.top_index, T.rel_zero_of_le le, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite ⟨S, hS⟩ ⟨S', hS'⟩)]

theorem potential_monotone_on_chain (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value S' ≤ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value S := by
  have h := as_degree_difference hS hS'
  rw [ring_like_structure_on_relation.top_index, T.rel_zero_of_le le, ENNReal.toReal_zero, sub_zero] at h
  linarith [ENNReal.toReal_nonneg (a := T.rel S S')]

theorem lub_of_monotone_sequence_converges {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value b = v := by
  obtain ⟨b, hb, lb⟩ := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.exists_sup_of_monotone_bddAbove ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => mono h) lim.bddAbove_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.const_sub (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value b.1))) fun n => ?_
  exact (T.rel_triangle_ineq _ (a n) U).trans_eq (by rw [T.rel_zero_of_le (hU ⟨n, rfl⟩), add_zero, rel_equals_potential_difference b.2 (ha n) (hb n)])

theorem glb_of_antitone_sequence_converges {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value b = v := by
  obtain ⟨b, hb, lb⟩ := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.exists_inf_of_antitone_bddBelow ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => anti h) lim.bddBelow_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.sub_const (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value b.1))) fun n => ?_
  exact (T.rel_triangle_ineq U (a n) _).trans_eq (by rw [T.rel_zero_of_le (hU ⟨n, rfl⟩), zero_add, rel_equals_potential_difference (ha n) b.2 (hb n)])

theorem submodule_set_has_lub {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.power_2 φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let K := {X | X ∈ T.L ι ∧ X ∈ lowerBounds (upperBounds G)}
  have sup_mem : ∀ X ∈ K, ∀ Y ∈ K, X ⊔ Y ∈ K := fun X hX Y hY =>
    ⟨(T.L ι).sup_mem hX.1 hY.1, fun U hU => sup_le (hX.2 hU) (hY.2 hU)⟩
  have bdd : BddAbove (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value '' K) := ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact potential_monotone_on_chain hS hX.1 (hX.2 le)⟩
  have w : T.power_2 φ (T.o.pow ι) ∈ K := ⟨eval_of_le_member_in_le φ (T.o_in_C_unit ι), fun U hU => hU hφ⟩
  obtain ⟨u, -, hu, apply_hg_mem⟩ := exists_seq_tendsto_sSup ⟨_, Set.mem_image_of_mem T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value w⟩ bdd
  choose X hX h_det_unit using apply_hg_mem
  have action_preserves_domain_bounded_lattice_approximation : ∀ n, partialSups X n ∈ K := fun n => by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ sup_mem fun i _ => hX i
  obtain ⟨b, hbL, h_shift_translation, boolean_component_weight⟩ := lub_of_monotone_sequence_converges (fun n => (action_preserves_domain_bounded_lattice_approximation n).1) (partialSups X).monotone
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (hu.congr fun n => (h_det_unit n).symm) tendsto_const_nhds
      (fun n => potential_monotone_on_chain (action_preserves_domain_bounded_lattice_approximation n).1 (hX n).1 (le_partialSups X n)) fun n => le_csSup bdd ⟨_, action_preserves_domain_bounded_lattice_approximation n, rfl⟩)
  have h_derivative_bound_2 : b ∈ K := ⟨hbL, fun U hU => h_shift_translation.2 (by rintro _ ⟨n, rfl⟩; exact (action_preserves_domain_bounded_lattice_approximation n).2 hU)⟩
  refine ⟨b, hbL, fun g hg => ?_, fun U hU => h_derivative_bound_2.2 hU⟩
  have hc : b ⊔ T.shift_join φ g ∈ K := sup_mem b h_derivative_bound_2 _ ⟨T.sup_power_mem φ g (hG g hg), fun U hU => sup_le (hU hg) (hU hφ)⟩
  have hcb : b ⊔ T.shift_join φ g ≤ b := T.strict (by
    rw [rel_equals_potential_difference hc.1 hbL le_sup_left, ENNReal.ofReal_eq_zero, sub_nonpos, boolean_component_weight]
    exact le_csSup bdd ⟨_, hc, rfl⟩)
  exact (show g ≤ T.shift_join φ g from le_sup_left).trans (le_sup_right.trans hcb)

end entropy_decomposition_determinant.scaled_increment_density
