module

public import Proofs.prob_measure_bounds
public import Proofs.modular_expectation_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability

variable {q q' : ℕ}

theorem depends_on_singleton_modular_update_probability_2 (q l : ℕ) : DependsOn (mv_polynomial_var_image q l) (({index_shift_fn q l} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
  fun ω ω' h => by simp only [mv_polynomial_var_image, h (index_shift_fn q l) (by simp)]

def extract_node_data [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (class_with_size_at_least_two.size (index_shift_fn q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (fin_equiv_zmod_modular_update_probability_3 q)
theorem proj_eq_equiv_apply [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : product_finite_type) : mv_polynomial_var_image q l ω = extract_node_data h l (ω (index_shift_fn q l)) := rfl

theorem proj_satisfies_property [NeZero q] (h : 2 ≤ q) (l : ℕ) : uniform_random_variable (mv_polynomial_var_image q l) :=
  (well_behaved_via_embedding h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.funUnique Unit _))

theorem indep_distinct_projections {l l' : ℕ} (ne : index_shift_fn q l ≠ index_shift_fn q' l') : Indep (mv_polynomial_var_image q l) (mv_polynomial_var_image q' l') :=
  indep_of_disjoint_supports_probabilistic_independence_bounds (depends_on_singleton_modular_update_probability_2 q l) (depends_on_singleton_modular_update_probability_2 q' l') (by simpa using ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (box_dim : ℕ) (q' box_nat : ℕ)

def shift_element (v : ℤ) (ω : product_finite_type) : product_finite_type :=
  Function.update ω (index_shift_fn q box_dim) ((extract_node_data h box_dim).symm (mv_polynomial_var_image q box_dim ω - (v * (mv_polynomial_var_image q' box_nat ω).val : ℤ)))

theorem update_changes_projection (v : ℤ) (ω : product_finite_type) :
    mv_polynomial_var_image q box_dim (shift_element h box_dim q' box_nat v ω) = mv_polynomial_var_image q box_dim ω - (v * (mv_polynomial_var_image q' box_nat ω).val : ℤ) := by
  rw [proj_eq_equiv_apply h, shift_element, Function.update_self, Equiv.apply_symm_apply]
theorem update_preserves_other_index (v : ℤ) (ω : product_finite_type) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ≠ index_shift_fn q box_dim) : shift_element h box_dim q' box_nat v ω n = ω n :=
  Function.update_of_ne hn _ _
theorem shift_zero_id_shift_sublattice_action (ω : product_finite_type) : shift_element h box_dim q' box_nat 0 ω = ω := by
  simp [shift_element, proj_eq_equiv_apply h]

variable {box_dim q' box_nat} (ne : index_shift_fn q box_dim ≠ index_shift_fn q' box_nat)
include ne
theorem update_preserves_other_projection (v : ℤ) (ω : product_finite_type) : mv_polynomial_var_image q' box_nat (shift_element h box_dim q' box_nat v ω) = mv_polynomial_var_image q' box_nat ω := by
  rw [mv_polynomial_var_image, update_preserves_other_index _ _ _ _ _ _ ne.symm, mv_polynomial_var_image]
theorem shift_additivity_shift_sublattice_action_2 (v v' : ℤ) (ω : product_finite_type) :
    shift_element h box_dim q' box_nat v (shift_element h box_dim q' box_nat v' ω) = shift_element h box_dim q' box_nat (v + v') ω := by
  rw [shift_element, update_changes_projection, update_preserves_other_projection h ne, shift_element, Function.update_idem, shift_element]
  congr 2
  push_cast
  ring

def update_perm (v : ℤ) : Equiv.Perm product_finite_type where
  toFun := shift_element h box_dim q' box_nat v
  invFun := shift_element h box_dim q' box_nat (-v)
  left_inv ω := by rw [shift_additivity_shift_sublattice_action_2 h ne, neg_add_cancel, shift_zero_id_shift_sublattice_action]
  right_inv ω := by rw [shift_additivity_shift_sublattice_action_2 h ne, add_neg_cancel, shift_zero_id_shift_sublattice_action]

theorem update_is_renaming (v : ℤ) : Renaming (update_perm h ne v) {index_shift_fn q box_dim, index_shift_fn q' box_nat} := by
  refine ⟨fun ω => funext fun n => update_preserves_other_index _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have teichmuller_lift_zero_teichmuller_lift_aggregation : ω (index_shift_fn q box_dim) = ω' (index_shift_fn q box_dim) := congrFun e ⟨index_shift_fn q box_dim, by simp⟩
  have mv_polynomial_split_var_equiv : ω (index_shift_fn q' box_nat) = ω' (index_shift_fn q' box_nat) := congrFun e ⟨index_shift_fn q' box_nat, by simp⟩
  change shift_element h box_dim q' box_nat v ω n = shift_element h box_dim q' box_nat v ω' n
  by_cases hn : n.1 = index_shift_fn q box_dim
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [shift_element, Function.update_self, mv_polynomial_var_image, teichmuller_lift_zero_teichmuller_lift_aggregation, mv_polynomial_split_var_equiv]
  · rw [update_preserves_other_index _ _ _ _ _ _ hn, update_preserves_other_index _ _ _ _ _ _ hn]
    exact congrFun e n

def update_group_element (v : ℤ) : equiv_relabeling_as_monodromy_matrix := ⟨update_perm h ne v, _, update_is_renaming h ne v⟩
theorem update_group_hom (v v' : ℤ) : update_group_element h ne (v + v') = update_group_element h ne v * update_group_element h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (shift_additivity_shift_sublattice_action_2 h ne v v' ω).symm)
theorem update_action_on_projection (v : ℤ) :
    loc_rename (update_group_element h ne v) (mv_polynomial_var_image q box_dim) = fun ω => mv_polynomial_var_image q box_dim ω + (v * (mv_polynomial_var_image q' box_nat ω).val : ℤ) :=
  funext fun ω => (update_changes_projection h box_dim q' box_nat (-v) ω).trans (by push_cast; ring)
theorem involution_fixes_reindexed_element (v : ℤ) : loc_rename (update_group_element h ne v) (mv_polynomial_var_image q' box_nat) = mv_polynomial_var_image q' box_nat :=
  funext fun ω => update_preserves_other_projection h ne (-v) ω
end Shift

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability
