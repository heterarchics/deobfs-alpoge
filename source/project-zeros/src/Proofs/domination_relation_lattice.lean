module

public import Proofs.approximation_bound_lift
public import Proofs.submodule_reindex_membership

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matroid_structure_entropy_decomposition_determinant_3
open submodule_reindex_membership
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem mordell_weil_lattice_step.equiv_reindex {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y}
    (h : A.mordell_weil_lattice_step ι S a 0 X y)
    (e : ι ≃ κ) (hT : matroid_structure_entropy_decomposition_determinant_3.equiv_index e S = T) (hb : ∀ i, b (e i) = a i) : A.mordell_weil_lattice_step κ T b 0 X y := by
  obtain rfl : b = fun k => a (e.symm k) := funext fun k => by simpa using hb (e.symm k)
  exact hT ▸ h.equiv_index e

theorem sum_sum_comm_ineq (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S ≤
      A.total_log_prime_weighted_measure (left_inclusion_matrix (ι ⊕ μ) (κ ⊕ ν)) (equiv_index (Equiv.sumSumSumComm ι κ μ ν) (add_bounded_sub_properties S (add_bounded_sub_properties T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  rw [submodule_reindex_membership.fromBlocks_submatrix_eq_sumSumSumComm, measure_submatrix_equiv_invariant, measure_block_diag_add]
  exact le_self_add

theorem mordell_weil_lattice_step.flat_combine_exists_bound {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ}
    {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'}
    (h' : A.mordell_weil_lattice_step (κ ⊕ ν) (add_bounded_sub_properties (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.mordell_weil_lattice_step (ι ⊕ μ) (add_bounded_sub_properties (submodule_map_sum_elim_zero S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S + X ≤ X'' ∧
      A.mordell_weil_lattice_step ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (add_bounded_sub_properties S (add_bounded_sub_properties T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← submodule_reindex_membership.flat_commutes_with_sumSumSumComm (V := T)] at h'
  rw [← submodule_reindex_membership.commutes_with_sumSumSumComm (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := mordell_weil_lattice_step.box_extend h' h
  rw [Sum.elim_zero_zero] at hc
  refine ⟨X'', le_trans (by gcongr; exact sum_sum_comm_ineq S T T') hX,
    hc.equiv_reindex _ (submodule_reindex_membership.map_equiv_symm_inv rfl) ?_⟩
  rintro ((_ | _) | _ | _) <;> rfl

variable (A) in
def domination_data_structure (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.mordell_weil_lattice_step ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.mordell_weil_lattice_step κ T b 0 X' y'

namespace domination_data_structure
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ}
  {d d' : ℝ}

theorem mono (h : A.domination_data_structure S a T b d) (hd : d' ≤ d) : A.domination_data_structure S a T b d' := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  exact ⟨X', y', h1, by linarith, h3⟩

theorem trans (h : A.domination_data_structure S a T b d) (h' : A.domination_data_structure T b V c d') : A.domination_data_structure S a V c (d + d') := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  obtain ⟨X'', y'', h_coeff_eq_5, h2', h_g3_fixed⟩ := h' X' y' h3
  exact ⟨X'', y'', h1.trans h_coeff_eq_5, by linarith, h_g3_fixed⟩

theorem equiv_reindex (e : ι ≃ κ) (hT : equiv_index e S = T) (hb : ∀ i, b (e i) = a i) : A.domination_data_structure S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.equiv_reindex e hT hb⟩

theorem associativity_x : A.domination_data_structure (add_bounded_sub_properties (add_bounded_sub_properties S T) V) (Sum.elim (Sum.elim a b) c)
    (add_bounded_sub_properties S (add_bounded_sub_properties T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  equiv_reindex _ submodule_reindex_membership.map_equiv_sum_assoc (by rintro ((_ | _) | _) <;> rfl)

theorem assoc_left_domination_relation_algebraic_3 : A.domination_data_structure (add_bounded_sub_properties S (add_bounded_sub_properties T V)) (Sum.elim a (Sum.elim b c))
    (add_bounded_sub_properties (add_bounded_sub_properties S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  equiv_reindex _ (submodule_reindex_membership.map_equiv_symm_inv submodule_reindex_membership.map_equiv_sum_assoc) (by rintro (_ | _ | _) <;> rfl)

theorem swap : A.domination_data_structure (add_bounded_sub_properties S (add_bounded_sub_properties T V)) (Sum.elim a (Sum.elim b c))
    (add_bounded_sub_properties T (add_bounded_sub_properties S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  equiv_reindex _ submodule_reindex_membership.map_equiv_sum_rotate (by rintro (_ | _ | _) <;> rfl)

theorem left (e : ι ≃ κ) (hT : equiv_index e S = T) (hb : ∀ i, b (e i) = a i) :
    A.domination_data_structure (add_bounded_sub_properties S V) (Sum.elim a c) (add_bounded_sub_properties T V) (Sum.elim b c) 0 :=
  equiv_reindex (e.sumCongr (Equiv.refl μ)) (by rw [submodule_reindex_membership.comap_sum_congr, hT, submodule_reindex_membership.map_equiv_refl])
    (by rintro (i | _); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : equiv_index e S = T) (hb : ∀ i, b (e i) = a i) :
    A.domination_data_structure (add_bounded_sub_properties V S) (Sum.elim c a) (add_bounded_sub_properties V T) (Sum.elim c b) 0 :=
  equiv_reindex ((Equiv.refl μ).sumCongr e) (by rw [submodule_reindex_membership.comap_sum_congr, hT, submodule_reindex_membership.map_equiv_refl])
    (by rintro (_ | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.domination_data_structure S a S a' (α * finite_strict_complete_distance.is_pow_of_succ S) := by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact fun X y hc => ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem matrix_row_entry {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.domination_data_structure (add_bounded_sub_properties (g_S_bound g S) V) (Sum.elim b c) (add_bounded_sub_properties (add_bounded_sub_properties S ⊥) V) (Sum.elim (Sum.elim a b) c)
      (-row_support_log_sum g) := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := mordell_weil_lattice_step.matrix_row_entry hg hab hc
  exact ⟨X', y', le_self_add.trans h1, by linarith, h3⟩

private theorem exists_solution_zero_rhs {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)) :
    ∃ X, A.mordell_weil_lattice_step (ι ⊕ κ) S (Sum.elim 0 0) 0 X 0 := by
  obtain ⟨X, h⟩ := mordell_weil_lattice_step.sub_additive_bound_linear S 0
  rw [zero_mul] at h
  exact ⟨X, by rw [Sum.elim_zero_zero]; exact h⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) :
    A.domination_data_structure (add_bounded_sub_properties (flat Q) V) (Sum.elim 0 c) (add_bounded_sub_properties Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨schwarz_form_and_metric_smoothness, h0⟩ := exists_solution_zero_rhs (add_bounded_sub_properties (submodule_map_sum_elim_zero Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := hc.flat_combine_exists_bound h0
  refine ⟨X'', _, le_self_add.trans (le_self_add.trans hX), by simp, hn.equiv_reindex
    ((Equiv.refl _).sumCongr ((Equiv.sumComm Empty μ).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [submodule_reindex_membership.comap_sum_congr, submodule_reindex_membership.map_equiv_refl, submodule_reindex_membership.comap_comp_2, submodule_reindex_membership.map_equiv_sum_comm, submodule_reindex_membership.map_equiv_sum_empty]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

theorem submodule_map_sum_elim_zero (Q : A.M.Sub (ι ⊕ κ)) :
    A.domination_data_structure (add_bounded_sub_properties (submodule_map_sum_elim_zero Q) V) (Sum.elim 0 c) (add_bounded_sub_properties Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨schwarz_form_and_metric_smoothness, h0⟩ := exists_solution_zero_rhs (add_bounded_sub_properties (matroid_structure_entropy_decomposition_determinant_3.flat Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := h0.flat_combine_exists_bound hc
  refine ⟨X'', _, le_add_self.trans hX, le_rfl, hn.equiv_reindex
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [submodule_reindex_membership.comap_sum_congr, submodule_reindex_membership.map_equiv_refl, submodule_reindex_membership.map_equiv_sum_empty]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

end domination_data_structure

theorem additive_submodule_elimination_and_entropy (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.weighted_entropy_sum_submodule_elimination_and_entropy (Sum.elim U U') (Sum.elim a a') = A.weighted_entropy_sum_submodule_elimination_and_entropy U a + A.weighted_entropy_sum_submodule_elimination_and_entropy U' a' := by
  simp [weighted_entropy_sum_submodule_elimination_and_entropy, Fintype.sum_sum_type]

theorem weighted_sum_equivariant (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.weighted_entropy_sum_submodule_elimination_and_entropy (U ∘ e) (a ∘ e) = A.weighted_entropy_sum_submodule_elimination_and_entropy U a :=
  e.sum_comp fun i => a i * finite_strict_complete_distance.is_pow_of_succ (U i) + Real.binEntropy (finite_strict_complete_distance.is_pow_of_succ (U i))

theorem bot_zero (a : ι → ℝ) : A.weighted_entropy_sum_submodule_elimination_and_entropy (fun _ => ⊥) a = 0 := by
  simp [weighted_entropy_sum_submodule_elimination_and_entropy, finite_strict_complete_distance.rank_bot_zero]

theorem empty_zero_submodule_elimination_and_entropy [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.weighted_entropy_sum_submodule_elimination_and_entropy U a = 0 := by
  simp [weighted_entropy_sum_submodule_elimination_and_entropy]

end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
