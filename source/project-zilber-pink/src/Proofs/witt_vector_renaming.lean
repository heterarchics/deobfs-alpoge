import Proofs.witt_vector_rep_conditions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace scaling_embedding_opaque

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

theorem scaling_identity_dense_submodule_perm_action {S : zeta_measure_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) (h : exists_renaming_subgroup) (a : ℕ) :
    (def_witt_vector_rep R h 1 a).up = h • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam (Function.Embedding.refl ℕ) (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p m)) := by
  have one : transported_element (R.X.act.hom_is_group_hom 1) (R.X.coordinate_cell a).up = (R.X.coordinate_cell a).up := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← equivariant_zeta_structure.coordinate_cell_up_is_zeta, ← one]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem embedding_index_eq_scaled_opaque {S : zeta_measure_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) (h : exists_renaming_subgroup) (a : ℕ) :
    (def_witt_vector_rep R h 1 a).bounded_of_succ = h • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam (Function.Embedding.refl ℕ) (hyp (1 : transfer_structure_congruence p m) a) := by
  have one : transported_element (R.X.act.hom_is_group_hom 1) (R.X.coordinate_cell a).bounded_of_succ = (R.X.coordinate_cell a).bounded_of_succ := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (hyp_satisfies_property 1 a)), ← equivariant_zeta_structure.single_index_downward_eq_zeta, ← one]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem dense_opaque_membership [W.IsDense] (S : zeta_measure_structure D) {γ : ℝ → ℝ≥0} (hγ : polynomial_function_family p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (m a : ℕ) :
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι a} (S.modular_filter_def γ lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a : localization_at_prime_derivation_existence_localization p m))) := by
  rw [S.fg_case_simplifies (Submodule.fg_span_singleton _)]
  refine (S.constructed_object_properties_for_finitely_generated hγ (Submodule.fg_span_singleton _)).2.1.indep_implies_determined fun ω ω' e => funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show theta_specialization ι v.1 ω = theta_specialization ι v.1 ω'
  rw [← hc, theta_specialization, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_3]
  exact congrArg (c * ·) (dep_on_indexed_element (Finset.mem_singleton_self _) e)

theorem perm_action_preserves_opaque {X : Type} [MulAction probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix X] {y : X} {n : pair_index_type_entropy_decomposition_determinant} (hy : probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {n} y)
    (σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix)
    (hg : ∀ I : Finset pair_index_type_entropy_decomposition_determinant, tree_node_tree_pullback_submodule.move g.1 (submodule_family_from_aux I) = submodule_family_from_aux (I.image σ) ∧
      tree_node_tree_pullback_submodule.move g.1 (identity_lift_in_equivalence_class I) = identity_lift_in_equivalence_class (I.image σ)) :
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {σ n} (g • y) := by
  have hB : (probabilistic_independence_bounds.partition_block.mk g {n}).is_pull_family (g • y) := by
    show probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (probabilistic_independence_bounds.partition_block.boundary_relation_iff (B := ⟨g, {n}⟩) (B' := probabilistic_independence_bounds.partition_block.image_finset_under_embedding_dense_module_evaluation {σ n}) ?_ ?_ (g • y)).1 hB
  · simpa [probabilistic_independence_bounds.partition_block.is_pull_family, probabilistic_independence_bounds.partition_block.image_finset_under_embedding_dense_module_evaluation] using this
  · show tree_node_tree_pullback_submodule.move g.1 (submodule_family_from_aux {n}) = tree_node_tree_pullback_submodule.move (1 : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix).1 (submodule_family_from_aux {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show tree_node_tree_pullback_submodule.move g.1 (identity_lift_in_equivalence_class {n}) = tree_node_tree_pullback_submodule.move (1 : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix).1 (identity_lift_in_equivalence_class {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end scaling_embedding_opaque

open scaling_embedding_opaque in
theorem namespace_witt_vector_fundamentals : scaling_embedding_opaque := by
  intro cs multiplicative_theta_operator_algebra real_commutation_property tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' one_point_weighted_sum_probabilistic_independence_bounds hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → probabilistic_independence_bounds.saturation_set → ZMod (p ^ (m + 1)) := fun l => theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)
  obtain ⟨I, hI⟩ := (module_action_property m Z).2
  obtain ⟨I', hI'⟩ := (module_action_property m Z').2
  set M := (I ∪ I').sup (fun n : pair_index_type_entropy_decomposition_determinant => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have tail_span : ∀ b, probabilistic_independence_bounds.trace_JAJA (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : pair_index_type_entropy_decomposition_determinant => n.2) hb
    simp only [probabilistic_independence_bounds.trace_JAJA, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (decode_node A) F
  have tau_injective_at_zero : Function.Injective t := by
    have low : ∀ x, decode_node A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((decode_node A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := decode_node (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : pair_index_type_entropy_decomposition_determinant → pair_index_type_entropy_decomposition_determinant := fun n => (n.1, τ n.2)
  let I₀ : Finset pair_index_type_entropy_decomposition_determinant := Finset.univ.image fun k => probabilistic_independence_bounds.trace_JAJA (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [tau_injective_at_zero this]
  obtain ⟨σ, S₀, keep, sigma_property, fix⟩ := renaming_permutation_actions.exists_extension_inj_on_finset I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (probabilistic_independence_bounds.trace_JAJA (p ^ (m + 1)) (c k)) = probabilistic_independence_bounds.trace_JAJA (p ^ (m + 1)) (t k) := fun k => by
    rw [sigma_property _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, sieve_swap_invariance⟩ := size_preserving_perm_gives_renaming σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, probabilistic_independence_bounds.loc_action π (E (c k)) = E (t k) := fun k => by
    funext ω
    show theta_specialization ι (single_finsupp_probabilistic_independence_bounds (c k)) (g₀.symm ω) = theta_specialization ι (single_finsupp_probabilistic_independence_bounds (t k)) ω
    simp only [theta_specialization, single_finsupp_probabilistic_independence_bounds, probabilistic_independence_bounds.eval_single_probabilistic_independence_bounds]
    show (((g₀.symm ω (probabilistic_independence_bounds.trace_JAJA (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) = ((ω (probabilistic_independence_bounds.trace_JAJA (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (probabilistic_independence_bounds.trace_JAJA (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → probabilistic_independence_bounds.saturation_set → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have h_renaming_subset : ∀ {J : Finset pair_index_type_entropy_decomposition_determinant} {g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, probabilistic_independence_bounds.loc_action g (V b) = V b := fun left_kernel_of_one_minus_eps sub b =>
    probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds left_kernel_of_one_minus_eps (Finset.disjoint_singleton_right.2 fun h => tail_span b (sub h))
      (dep_on_indexed_element (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → probabilistic_independence_bounds.saturation_set → ZMod (p ^ (m + 1))), probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => Y α ω) →
      (∀ b, probabilistic_independence_bounds.loc_action (module_action_property m Y) (V b) = V b) →
      ∀ k, probabilistic_independence_bounds.loc_action (module_action_property m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show probabilistic_independence_bounds.loc_action (module_action_property m Y) (probabilistic_independence_bounds.loc_action π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have equiv_extension_preserves_injectivity : ∀ (Y : A → probabilistic_independence_bounds.saturation_set → ZMod (p ^ (m + 1))), probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => Y α ω) →
      (∀ b, probabilistic_independence_bounds.loc_action (module_action_property m Y) (V b) = V b) → probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (probabilistic_independence_bounds.index_pairing_independence.independent_proj_composed_embedding ι (1 : transfer_structure_congruence p m) c).loc_action (module_action_property m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → probabilistic_independence_bounds.saturation_set → ZMod (p ^ (m + 1))) (hY : probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => Y α ω))
      (hc : ∀ b, probabilistic_independence_bounds.loc_action (module_action_property m Y) (V b) = V b) (b : B),
      norm_compatibility_condition (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) (m + 1)) (build_multilinear_map_from_structure R) (Sum.elim Y V) (.inr b)
        (def_witt_vector_rep R (module_action_property m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨real_commutation_property p W D S U lam m hU hUI ok R (Sum.elim Y V) (module_action_property m Y * π) 1 (.inr b) (equiv_extension_preserves_injectivity Y hY hc) rfl (one_one_id _)
                               (carry Y hY hc),
      tm cs multiplicative_theta_operator_algebra p W D S U lam m hU hUI ok R (Sum.elim Y V) (module_action_property m Y * π) 1 (.inr b) (equiv_extension_preserves_injectivity Y hY hc) rfl (one_one_id _)
        (carry Y hY hc)⟩
  have hV := h_renaming_subset hI Finset.subset_union_left
  have hV' := h_renaming_subset hI' Finset.subset_union_right
  refine ⟨V, equiv_extension_preserves_injectivity Z one_point_weighted_sum_probabilistic_independence_bounds hV, equiv_extension_preserves_injectivity Z' hZ' hV', fun b => ⟨_, level Z one_point_weighted_sum_probabilistic_independence_bounds hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset pair_index_type_entropy_decomposition_determinant} {g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {probabilistic_independence_bounds.trace_JAJA (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g left_kernel_of_one_minus_eps sub y hy
    rw [mul_smul]
    refine perm_action_preserves_opaque hy σ π sieve_swap_invariance g J left_kernel_of_one_minus_eps (Finset.disjoint_singleton_left.2 fun h => tail_span b (sub ?_))
    rw [hσ] at h
    exact h
  have up := dense_opaque_membership S ok.pf lam ι m (c (.inr b))
  have bounded_of_succ := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine filtration_pair.ext ?_ ?_
  · rw [scaling_identity_dense_submodule_perm_action, scaling_identity_dense_submodule_perm_action, move hI Finset.subset_union_left up, move hI' Finset.subset_union_right up]
  · rw [embedding_index_eq_scaled_opaque, embedding_index_eq_scaled_opaque, move hI Finset.subset_union_left bounded_of_succ, move hI' Finset.subset_union_right bounded_of_succ]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
