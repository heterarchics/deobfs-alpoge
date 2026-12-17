module

public import Proofs.event_probability_bounds
public import Proofs.zmod_expectation_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability

variable {q q' : ℕ}

theorem depends_on_singleton_modular_update_probability_3 (q l : ℕ) :
    DependsOn (submodule_finite_support_basis q l) (({trace_JAJA q l} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e =>
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q)) (e _ (by simp))

def extended_ideal_generator [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (class_with_size_at_least_two.size (trace_JAJA q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (fin_equiv_zmod_modular_update_probability_3 q)
theorem eval_eq_subst_modular_update_probability [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : saturation_set) :
    submodule_finite_support_basis q l ω = extended_ideal_generator h l (ω (trace_JAJA q l)) := rfl

theorem eval_is_monic [NeZero q] (h : 2 ≤ q) (l : ℕ) : proper_analytic_action_data (submodule_finite_support_basis q l) :=
  independent_family_measure.is_and_card_implies_surjective_independent_family_measure_3 (is_probabilistic_independence_bounds_3 h l)
    ((independent_family_measure.card_singleton_partition h l).trans (ZMod.card q).symm)

theorem eval_indep_distinct_vars {l l' : ℕ} (ne : trace_JAJA q l ≠ trace_JAJA q' l') : Indep (submodule_finite_support_basis q l) (submodule_finite_support_basis q' l') :=
  indep_of_disjoint_index_sets (depends_on_singleton_modular_update_probability_3 q l) (depends_on_singleton_modular_update_probability_3 q' l') (Finset.disjoint_singleton.2 ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (box_dim : ℕ) (q' box_nat : ℕ)

def shift_action_shift_sublattice_action (v : ℤ) (ω : saturation_set) : saturation_set :=
  Function.update ω (trace_JAJA q box_dim) ((extended_ideal_generator h box_dim).symm (submodule_finite_support_basis q box_dim ω - (v * (submodule_finite_support_basis q' box_nat ω).val : ℤ)))

theorem update_eval_q (v : ℤ) (ω : saturation_set) :
    submodule_finite_support_basis q box_dim (shift_action_shift_sublattice_action h box_dim q' box_nat v ω) = submodule_finite_support_basis q box_dim ω - (v * (submodule_finite_support_basis q' box_nat ω).val : ℤ) := by
  simp [shift_action_shift_sublattice_action, eval_eq_subst_modular_update_probability h]

theorem update_at_other_unchanged (v : ℤ) (ω : saturation_set) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ≠ trace_JAJA q box_dim) :
    shift_action_shift_sublattice_action h box_dim q' box_nat v ω n = ω n := Function.update_of_ne hn _ _

theorem shift_zero_identity_shift_sublattice_action (ω : saturation_set) : shift_action_shift_sublattice_action h box_dim q' box_nat 0 ω = ω := by simp [shift_action_shift_sublattice_action, eval_eq_subst_modular_update_probability h]

variable {box_dim q' box_nat} (ne : trace_JAJA q box_dim ≠ trace_JAJA q' box_nat)
include ne
theorem update_preserves_qprime_eval (v : ℤ) (ω : saturation_set) : submodule_finite_support_basis q' box_nat (shift_action_shift_sublattice_action h box_dim q' box_nat v ω) = submodule_finite_support_basis q' box_nat ω :=
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q')) (update_at_other_unchanged h box_dim q' box_nat v ω (Ne.symm ne))

theorem shift_additivity_shift_sublattice_action_3 (v v' : ℤ) (ω : saturation_set) :
    shift_action_shift_sublattice_action h box_dim q' box_nat v (shift_action_shift_sublattice_action h box_dim q' box_nat v' ω) = shift_action_shift_sublattice_action h box_dim q' box_nat (v + v') ω := by
  have hX := update_eval_q h box_dim q' box_nat v' ω
  have hY := update_preserves_qprime_eval h ne v' ω
  unfold shift_action_shift_sublattice_action at *
  rw [Function.update_idem, hX, hY]
  exact congrArg (fun x => Function.update ω (trace_JAJA q box_dim) ((extended_ideal_generator h box_dim).symm x)) (by push_cast; ring)

def update_perm (v : ℤ) : Equiv.Perm saturation_set where
  toFun := shift_action_shift_sublattice_action h box_dim q' box_nat v
  invFun := shift_action_shift_sublattice_action h box_dim q' box_nat (-v)
  left_inv ω := by rw [shift_additivity_shift_sublattice_action_3 h ne, neg_add_cancel, shift_zero_identity_shift_sublattice_action]
  right_inv ω := by rw [shift_additivity_shift_sublattice_action_3 h ne, add_neg_cancel, shift_zero_identity_shift_sublattice_action]

theorem renaming_supported_on_pair (v : ℤ) : Renaming (update_perm h ne v) {trace_JAJA q box_dim, trace_JAJA q' box_nat} := by
  refine ⟨fun ω => funext fun n => update_at_other_unchanged h box_dim q' box_nat v ω fun e => n.2 (by simp [e]),
    fun ω ω' e => ?_⟩
  have variable_in_iterated_poly_has_degree_one := depends_on_singleton_modular_update_probability_3 q box_dim fun n hn => congrFun e ⟨n, by simp_all⟩
  have discriminant_coeff := depends_on_singleton_modular_update_probability_3 q' box_nat fun n hn => congrFun e ⟨n, by simp_all⟩
  refine funext fun ⟨n, hn⟩ => show shift_action_shift_sublattice_action h box_dim q' box_nat v ω n = shift_action_shift_sublattice_action h box_dim q' box_nat v ω' n from ?_
  by_cases hx : n = trace_JAJA q box_dim
  · subst hx; simp [shift_action_shift_sublattice_action, variable_in_iterated_poly_has_degree_one, discriminant_coeff]
  · simp only [update_at_other_unchanged h box_dim q' box_nat v _ hx, congrFun e ⟨n, hn⟩]

def update_group_element (v : ℤ) : equiv_relabeling_as_monodromy_matrix := ⟨update_perm h ne v, _, renaming_supported_on_pair h ne v⟩
theorem renaming_mul_homomorphism (v v' : ℤ) : update_group_element h ne (v + v') = update_group_element h ne v * update_group_element h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (shift_additivity_shift_sublattice_action_3 h ne v v' ω).symm)

theorem renaming_action_on_q_eval (v : ℤ) :
    loc_action (update_group_element h ne v) (submodule_finite_support_basis q box_dim) = fun ω => submodule_finite_support_basis q box_dim ω + (v * (submodule_finite_support_basis q' box_nat ω).val : ℤ) :=
  funext fun ω => (update_eval_q h box_dim q' box_nat (-v) ω).trans (by push_cast; ring)

theorem renaming_fixes_qprime_eval (v : ℤ) : loc_action (update_group_element h ne v) (submodule_finite_support_basis q' box_nat) = submodule_finite_support_basis q' box_nat :=
  funext fun ω => update_preserves_qprime_eval h ne (-v) ω

end Shift

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability
