module
public import Proofs.lattice_weight_antitone
import Proofs.entropy_independence_2
import Proofs.agreement_on_index_sets

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.renaming_invariance_probability

theorem disjoint_rename_move (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (I' : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (submodule_family_from_aux I).move g.1 = submodule_family_from_aux I' ∧ (identity_lift_in_equivalence_class I).move g.1 = identity_lift_in_equivalence_class I' := by
  obtain ⟨σ, hσ, -, hd, hfix⟩ := v_exists_g_symmetry I I
  obtain ⟨g, hg, -, hm⟩ := size_preserving_perm_gives_renaming σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  exact ⟨_, ⟨g, _, hg⟩, (hd.mono_right Finset.subset_union_left).symm, hg, hm I⟩

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N}

private theorem loc_expectation_finite_sum {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (p : coordinate_function_space N → Prop) :
    holomorphic_function.probability_x (fun a => p (g (extend_2 I a))) = holomorphic_function.probability_x fun a => p (extend_2 I a) := by
  classical
  have key : ∀ a, g (extend_2 I a) = extend_2 I fun n => g (extend_2 I a) n := fun a => by
    funext n
    by_cases hn : n ∈ I
    · simp [extend_2, hn]
    · rw [nonzero_eval_subtype.mask_eq_zero_iff.1 (hg.1 _) n hn]; simp [extend_2, hn]
  have inj : Function.Injective fun a (n : I) => g (extend_2 I a) n := fun a b e => by
    have e' := g.injective ((key a).trans ((congrArg (extend_2 I) e).trans (key b).symm))
    funext n; simpa [extend_2, n.2] using congrFun e' n
  set e := Equiv.ofBijective _ inj.bijective_of_finite
  simp only [show ∀ a, g (extend_2 I a) = extend_2 I (e a) from key, holomorphic_function.probability_x]
  congr 2
  exact Finset.card_equiv e (by simp)

private theorem probability_factorization_independent {α β : Type} (f : coordinate_function_space N → α) (f' : coordinate_function_space N → β)
    (h : matrix_eq_entrywise I (Setoid.ker f ⊓ Setoid.ker f') = matrix_eq_entrywise I (Setoid.ker f) + matrix_eq_entrywise I (Setoid.ker f')) (a : α) (b : β) :
    holomorphic_function.probability_x (fun c => (f (extend_2 I c), f' (extend_2 I c)) = (a, b)) =
      holomorphic_function.probability_x (fun c => f (extend_2 I c) = a) * holomorphic_function.probability_x fun c => f' (extend_2 I c) = b := by
  have hH : ∀ {γ : Type} (u : coordinate_function_space N → γ), matrix_eq_entrywise I (Setoid.ker u) = holomorphic_function.H fun c => u (extend_2 I c) :=
    fun u => (eq_quotient_mk I _).trans (holomorphic_function.entropy_eq_under_bijection fun x y =>
      (Quotient.eq (r := Setoid.ker u)).symm)
  have hp := hH fun c => (f c, f' c)
  rw [show Setoid.ker (fun c => (f c, f' c)) = Setoid.ker f ⊓ Setoid.ker f' from
    Setoid.ext fun _ _ => Prod.ext_iff] at hp
  simpa only [Prod.mk.injEq] using holomorphic_function.entropy_additivity_independence (by rw [← hp, ← hH, ← hH, h]) a b

theorem rename_alignment_existence {Y Y' : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I) {g : Equiv.Perm (coordinate_function_space N)}
    (hg : Renaming g I) (h : matrix_eq_entrywise I (Y ⊓ Y') = matrix_eq_entrywise I Y + matrix_eq_entrywise I Y')
    (h' : matrix_eq_entrywise I (Y ⊓ Y'.move g) = matrix_eq_entrywise I Y + matrix_eq_entrywise I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  have mv : ∀ (S : tree_node_tree_pullback_submodule N) (p : Equiv.Perm (coordinate_function_space N)),
      Setoid.ker (fun ω => Quotient.mk S (p.symm ω)) = S.move p := fun _ _ => Setoid.ext fun _ _ => Quotient.eq
  obtain ⟨k, hk, hf⟩ := equiv_basis_exists I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound ((hg.renaming_preserves_measure hY').1 e))) fun ⟨u, v⟩ => by
      have e1 := probability_factorization_independent (Quotient.mk Y) (Quotient.mk Y') (by rwa [Setoid.ker_mk_eq, Setoid.ker_mk_eq]) u v
      have e2 := probability_factorization_independent (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω)) (by rwa [Setoid.ker_mk_eq, mv]) u v
      have g_inverse_lipschitz := loc_expectation_finite_sum (g := g.symm) hg.action_preserves_membership fun ω => Quotient.mk Y' ω = v
      beta_reduce at e1 e2 g_inverse_lipschitz
      rw [← g_inverse_lipschitz, ← e2] at e1
      unfold holomorphic_function.probability_x at e1
      exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 e1
  have e := fun a => Prod.ext_iff.1 (hf (k.symm a))
  simp only [Equiv.apply_symm_apply] at e
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← mv, ← funext fun a => (e a).1, Setoid.ker_mk_eq]
  · rw [← mv, ← mv, ← funext fun a => (e a).2]

theorem additive_measure_split_exists_shift {I : Finset pair_index_type_entropy_decomposition_determinant} {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I)
    (h : matrix_eq_entrywise I (Y ⊓ Y') = matrix_eq_entrywise I Y + matrix_eq_entrywise I Y') :
    ∃ (k : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).is_pull_family I' := by
  obtain ⟨I', g, hd, hg, hf, -⟩ := disjoint_rename_move I
  have sub := Finset.subset_union_left (s₁ := I) (s₂ := I')
  have left_kernel_of_one_minus_eps : ∀ {Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant}, Z.is_pull_family I → Z.is_pull_family (I ∪ I') := fun one_point_weighted_sum_probabilistic_independence_bounds => (nonzero_eval_subtype.subset_reverses_order sub).trans one_point_weighted_sum_probabilistic_independence_bounds
  have h_is_pull_family_3 : (Y'.move g.1).is_pull_family I' := (hf ▸ (tree_node_tree_pullback_submodule.move_le_iff_le g.1).2 hY' : submodule_family_from_aux I' ≤ _)
  obtain ⟨k, hk, h_commutator_mem, poly_bound_5⟩ := rename_alignment_existence (left_kernel_of_one_minus_eps hY) (left_kernel_of_one_minus_eps hY') hg
    (by rw [subset_indep sub (le_inf hY hY'), subset_indep sub hY, subset_indep sub hY', h])
    (by rw [weight_additive_disjoint hd hY h_is_pull_family_3, subset_indep sub hY,
      subset_indep Finset.subset_union_right h_is_pull_family_3])
  exact ⟨⟨k, _, hk⟩, I', hd, h_commutator_mem, poly_bound_5 ▸ h_is_pull_family_3⟩

end entropy_decomposition_determinant.renaming_invariance_probability
