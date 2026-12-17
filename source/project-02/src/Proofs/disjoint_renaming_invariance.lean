module

public import Proofs.entropy_decomposition
import Proofs.entropy_cardinality_fibers
import Proofs.index_agreement_congruence

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.renaming_invariance_probability

theorem exists_disjoint_renaming_extension (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (I' : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (submodule_family_from_aux I).move g.1 = submodule_family_from_aux I' ∧ (sqrt_2 I).move g.1 = sqrt_2 I' := by
  obtain ⟨σ, size, -, exists_independent_single_family, fix⟩ := exists_perm_disjoint_image I ∅
  obtain ⟨g, hg, -, move⟩ := size_preserving_perm_gives_renaming σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, exists_independent_single_family.symm.mono_left Finset.subset_union_right, hg, move I⟩

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N}

private theorem renaming_invariance_of_count {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (p : coordinate_function_space N → Prop) :
    gl_index_type.probability_x (fun a => p (g (cast_succ_2 I a))) = gl_index_type.probability_x fun a => p (cast_succ_2 I a) := by
  classical
  let e : ((n : I) → Fin (class_with_size_at_least_two.size (n : N))) → (n : I) → Fin (class_with_size_at_least_two.size (n : N)) :=
    fun a n => g (cast_succ_2 I a) n
  have comm : ∀ a, cast_succ_2 I (e a) = g (cast_succ_2 I a) := fun a => funext fun n => by
    by_cases hn : n ∈ I
    · simp [cast_succ_2, hn, e]
    · rw [nonzero_eval_subtype.agree_off_iff.1 (hg.1 _) n hn]
      simp [cast_succ_2, hn]
  have inj : Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [cast_succ_2] using this
  unfold gl_index_type.probability_x
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]

private theorem independent_kernel_count_product {α β : Type} (f : coordinate_function_space N → α) (f' : coordinate_function_space N → β)
    (h : transition_coefficient_transition_coefficients I (Setoid.ker f ⊓ Setoid.ker f') = transition_coefficient_transition_coefficients I (Setoid.ker f) + transition_coefficient_transition_coefficients I (Setoid.ker f')) (a : α) (b : β) :
    gl_index_type.probability_x (fun c => (f (cast_succ_2 I c), f' (cast_succ_2 I c)) = (a, b)) =
      gl_index_type.probability_x (fun c => f (cast_succ_2 I c) = a) * gl_index_type.probability_x fun c => f' (cast_succ_2 I c) = b := by
  have ker : ∀ {γ : Type} (k : coordinate_function_space N → γ), transition_coefficient_transition_coefficients I (Setoid.ker k) = gl_index_type.H fun c => k (cast_succ_2 I c) := fun k =>
    (eq_quotient_sum I _).trans (gl_index_type.entropy_eq_of_bijection_on_fibers fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair : Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using gl_index_type.card_product_of_independent_entropy h a b

theorem exists_renaming_aligning_meet {Y Y' : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I) {g : Equiv.Perm (coordinate_function_space N)}
    (hg : Renaming g I) (h : transition_coefficient_transition_coefficients I (Y ⊓ Y') = transition_coefficient_transition_coefficients I Y + transition_coefficient_transition_coefficients I Y')
    (h' : transition_coefficient_transition_coefficients I (Y ⊓ Y'.move g) = transition_coefficient_transition_coefficients I Y + transition_coefficient_transition_coefficients I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker : Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.move_preserves_measure hY').1
  obtain ⟨k, hk, e⟩ := derivation_conjugation_existence I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := independent_kernel_count_product (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only [Setoid.ker_mk_eq] using h) a b
      have existence_of_lattice_with_height_bound := independent_kernel_count_product (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show gl_index_type.probability_x (fun c => Quotient.mk Y' (g.symm (cast_succ_2 I c)) = b) = _ from
        renaming_invariance_of_count hg.one_inv_x fun ω => Quotient.mk Y' ω = b, ← law, gl_index_type.probability_x, gl_index_type.probability_x,
        div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at existence_of_lattice_with_height_bound
      unfold fiber_count_entropy_decomposition_determinant
      convert existence_of_lattice_with_height_bound.symm
  have back : ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [nonzero_eval_subtype.move_iff_symm, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [nonzero_eval_subtype.move_iff_symm, nonzero_eval_subtype.move_iff_symm, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]

theorem exists_disjoint_renaming_for_meet {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I)
    (h : transition_coefficient_transition_coefficients I (Y ⊓ Y') = transition_coefficient_transition_coefficients I Y + transition_coefficient_transition_coefficients I Y') :
    ∃ (k : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).is_pull_family I' := by
  obtain ⟨I', g, hd, hg, h_setoid_ker, -⟩ := exists_disjoint_renaming_extension I
  have left : I ⊆ I ∪ I' := Finset.subset_union_left
  have on : (Y'.move g.1).is_pull_family I' := h_setoid_ker.ge.trans ((tree_node_tree_pullback_submodule.move_le_iff_le _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := exists_renaming_aligning_meet ((nonzero_eval_subtype.support_antitone_subset left).trans hY)
    ((nonzero_eval_subtype.support_antitone_subset left).trans hY') hg
    (by rw [subset_indep left (le_inf hY hY'), subset_indep left hY, subset_indep left hY', h])
    (by rw [entropy_additive_disjoint hd hY on, subset_indep left hY, subset_indep Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩

end entropy_decomposition_determinant.renaming_invariance_probability
