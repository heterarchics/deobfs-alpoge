import Proofs.witt_vector_fundamentals

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace finsupp_support_smul

theorem norm_of_finset_sum {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (N : filtration_pair M) {σ : Type} (s : Finset σ)
    (u : σ → M.F)
    (hu : ∀ α ∈ s, N.good_matrix_predicate (u α)) : N.good_matrix_predicate (probabilistic_independence_bounds.box_finset_sum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.good_matrix_predicate (u α)) → N.good_matrix_predicate ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.H_dominates_image.mirror_smul_x N.H_dominates_image.mirror_point_n 0
    | cons a l ih =>
      intro hl
      exact N.H_dominates_image.mirror_add (hl a (List.mem_cons_self ..))
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem finsupp_single_coefficient_bound {p m : ℕ} (a c : ℕ) (i : ℕ) :
    diophantine_approximation_main_5 (Finsupp.single a 1) (span_scaled_element (single_finsupp_probabilistic_independence_bounds c : finsupp_zmod_p_pow p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_)
      (le_iSup (fun d => span_scaled_element (single_finsupp_probabilistic_independence_bounds c : finsupp_zmod_p_pow p m) i ⊓ level_set_submodule p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Dg : dense_data_structure W} [W.IsDense] (S : zeta_function_structure Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam)
include ok

private theorem group_action_on_coefficient {m : ℕ} (ι : ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix) {a : finsupp_zmod_p_pow p m}
    (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element a i) =
        S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) i (loc_rename g (teichmuller_rep_eval ι a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a i), S.lift_of_component ok.pf ha hi, (S.S_G_is ok.pf hi).eqv g _ (single_eval_is_measurable ha)]

end finsupp_support_smul

open finsupp_support_smul in
theorem assembled_witt_vector_fundamentals_2 : finsupp_support_smul := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ h_aeval_eq_5 a
  refine norm_of_finset_sum _ _ _ fun k _ => norm_of_finset_sum _ _ _ fun j _ =>
      (lifted_group_action_element R h g (decode_node A l)).H_dominates_image.mirror_smul_x ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) ((j : ℕ) + 1) (Z k) = finite_strict_complete_distance.cone_maps_to_cone _ ((R.hφ.comp (W.log_bound_invariant h)) Unit)
      (R.X.act.to_module_map g (R.X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds (decode_node A k)) ((j : ℕ) + 1)))) := by
    rw [← h_aeval_eq_5 k, ← group_action_on_coefficient S ok _ h (unnamed_module_map_teichmuller g _) hj, ← R.val _ (.inl (component_is_fg _ _)),
      R.X.r_equivariance_under_sl2z g _ (.inl (component_is_fg _ _)), map_commutes_with_generator]
    rfl
  rw [e]
  refine (probabilistic_independence_bounds.isometry_preserves_ternary_relation_iff _ _).2 ((probabilistic_independence_bounds.isometry_preserves_ternary_relation_iff _ _).2 ?_)
  exact R.X.single_index_compatible_with_zeta (.inl (component_is_fg _ _)) (finsupp_single_coefficient_bound _ _ _)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace scaling_embedding_opaque

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

theorem up_component_of_construction {S : zeta_function_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) (h : exists_renaming_subgroup)
    (a : ℕ) :
    (lifted_group_action_element R h 1 a).up = h • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam (Function.Embedding.refl ℕ)
        (to_subspace_family (single_finsupp_probabilistic_independence_bounds a : finsupp_zmod_p_pow p m)) := by
  have one : map_field_element (R.X.act.hom_is_group_hom 1) (R.X.coordinate_cell a).up = (R.X.coordinate_cell a).up :=
      step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← equivariant_zeta_structure.coordinate_cell_up_is_zeta, ← one]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem component_of_construction {S : zeta_function_structure D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : structure_data_witt_vector_fundamentals S U lam m) (h : exists_renaming_subgroup)
    (a : ℕ) :
    (lifted_group_action_element R h 1 a).eval_composed_with_w_nonzero = h • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam (Function.Embedding.refl ℕ)
        (hyp (1 : transfer_structure_congruence p m) a) := by
  have one : map_field_element (R.X.act.hom_is_group_hom 1) (R.X.coordinate_cell a).eval_composed_with_w_nonzero = (R.X.coordinate_cell a).eval_composed_with_w_nonzero :=
      step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (hyp_preserves_fg 1 a)), ← equivariant_zeta_structure.single_index_downward_eq_zeta, ← one]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem dense_submodule_membership [W.IsDense] (S : zeta_function_structure D) {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)
    (m a : ℕ) :
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι a} (S.conditional_majorant_definition γ lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds a : finsupp_zmod_p_pow p m))) := by
  rw [S.fg_s_implies_s_eq (Submodule.fg_span_singleton _)]
  refine (S.lift_properties_for_fg_elements hγ (Submodule.fg_span_singleton _)).2.1.atom_in_empty_support fun ω ω' e =>
      funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show teichmuller_rep_eval ι v.1 ω = teichmuller_rep_eval ι v.1 ω'
  rw [← hc, teichmuller_rep_eval, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_2]
  exact congrArg (c * ·) (depends_on_special_element (Finset.mem_singleton_self _) e)

theorem perm_equivariance_of_submodule {X : Type} [MulAction probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix X] {y : X} {n : pair_index_type_entropy_decomposition_determinant}
    (hy : probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {n} y)
    (σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix)
    (hg : ∀ I : Finset pair_index_type_entropy_decomposition_determinant, tree_node_tree_pullback_submodule.move g.1 (setoid_ker_on_subset I) = setoid_ker_on_subset (I.image σ) ∧
      tree_node_tree_pullback_submodule.move g.1 (sqrt_2 I) = sqrt_2 (I.image σ)) :
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {σ n} (g • y) := by
  have hB : (probabilistic_independence_bounds.partition_block.mk g {n}).is_pull_family (g • y) := by
    show probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (probabilistic_independence_bounds.partition_block.fixes_congr_of_eq_data (B := ⟨g, {n}⟩) (B' := probabilistic_independence_bounds.partition_block.identity_basis {σ n}) ?_ ?_
      (g • y)).1 hB
  · simpa [probabilistic_independence_bounds.partition_block.is_pull_family, probabilistic_independence_bounds.partition_block.identity_basis] using this
  · show tree_node_tree_pullback_submodule.move g.1 (setoid_ker_on_subset {n}) = tree_node_tree_pullback_submodule.move (1 : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix).1 (setoid_ker_on_subset {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show tree_node_tree_pullback_submodule.move g.1 (sqrt_2 {n}) = tree_node_tree_pullback_submodule.move (1 : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix).1 (sqrt_2 {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end scaling_embedding_opaque

open scaling_embedding_opaque in
theorem assembled_witt_vector_fundamentals_3 : scaling_embedding_opaque := by
  intro cs multiplication_is_invariant joint_vanishing_ideal tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' morphism_evaluation_at_points hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ (m + 1)) := fun l => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)
  obtain ⟨I, hI⟩ := (module_action_property m Z).2
  obtain ⟨I', hI'⟩ := (module_action_property m Z').2
  set M := (I ∪ I').sup (fun n : pair_index_type_entropy_decomposition_determinant => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have tail_span : ∀ b, probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : pair_index_type_entropy_decomposition_determinant => n.2) hb
    simp only [probabilistic_independence_bounds.index_shift_fn, F] at this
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
  let I₀ : Finset pair_index_type_entropy_decomposition_determinant := Finset.univ.image fun k => probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [tau_injective_at_zero this]
  obtain ⟨σ, S₀, keep, sigma_property, fix⟩ := renaming_permutation_actions.exists_perm_extending_inj_on I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (c k)) = probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (t k) :=
      fun k => by
    rw [sigma_property _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, sieve_swap_invariance⟩ := size_preserving_perm_gives_renaming σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, probabilistic_independence_bounds.loc_rename π (E (c k)) = E (t k) := fun k => by
    funext ω
    show teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (c k)) (g₀.symm ω) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (t k)) ω
    simp only [teichmuller_rep_eval, single_finsupp_probabilistic_independence_bounds, probabilistic_independence_bounds.eval_single_basis]
    show (((g₀.symm ω (probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) =
        ((ω (probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have h_renaming_subset : ∀ {J : Finset pair_index_type_entropy_decomposition_determinant} {g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, probabilistic_independence_bounds.loc_rename g (V b) = V b := fun left_kernel_of_one_minus_eps sub b =>
    probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint left_kernel_of_one_minus_eps (Finset.disjoint_singleton_right.2 fun h => tail_span b (sub h))
      (depends_on_special_element (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ (m + 1))), probabilistic_independence_bounds.uniform_random_variable (fun ω α => Y α ω) →
      (∀ b, probabilistic_independence_bounds.loc_rename (module_action_property m Y) (V b) = V b) →
      ∀ k, probabilistic_independence_bounds.loc_rename (module_action_property m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show probabilistic_independence_bounds.loc_rename (module_action_property m Y) (probabilistic_independence_bounds.loc_rename π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have bool_generator : ∀ (Y : A → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ (m + 1))), probabilistic_independence_bounds.uniform_random_variable (fun ω α => Y α ω) →
      (∀ b, probabilistic_independence_bounds.loc_rename (module_action_property m Y) (V b) = V b) →
          probabilistic_independence_bounds.uniform_random_variable (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (probabilistic_independence_bounds.index_pairing_independence.lifted_eval_independent_family ι (1 : transfer_structure_congruence p m) c).loc_rename (module_action_property m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ (m + 1)))
      (hY : probabilistic_independence_bounds.uniform_random_variable (fun ω α => Y α ω))
      (hc : ∀ b, probabilistic_independence_bounds.loc_rename (module_action_property m Y) (V b) = V b) (b : B),
      tor_semi_invariance_property (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) (evaluate_operator_expansion R) (Sum.elim Y V) (.inr b)
        (lifted_group_action_element R (module_action_property m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨joint_vanishing_ideal p W D S U lam m hU hUI ok R (Sum.elim Y V) (module_action_property m Y * π) 1 (.inr b) (bool_generator Y hY hc) rfl
                           (one_smul_2 _)
                           (carry Y hY hc),
      tm cs multiplication_is_invariant p W D S U lam m hU hUI ok R (Sum.elim Y V) (module_action_property m Y * π) 1 (.inr b)
          (bool_generator Y hY hc) rfl (one_smul_2 _)
        (carry Y hY hc)⟩
  have hV := h_renaming_subset hI Finset.subset_union_left
  have hV' := h_renaming_subset hI' Finset.subset_union_right
  refine ⟨V, bool_generator Z morphism_evaluation_at_points hV, bool_generator Z' hZ' hV', fun b => ⟨_, level Z morphism_evaluation_at_points hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset pair_index_type_entropy_decomposition_determinant} {g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g left_kernel_of_one_minus_eps sub y hy
    rw [mul_smul]
    refine perm_equivariance_of_submodule hy σ π sieve_swap_invariance g J left_kernel_of_one_minus_eps
        (Finset.disjoint_singleton_left.2 fun h => tail_span b (sub ?_))
    rw [hσ] at h
    exact h
  have up := dense_submodule_membership S ok.pf lam ι m (c (.inr b))
  have eval_composed_with_w_nonzero := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine filtration_pair.ext ?_ ?_
  · rw [up_component_of_construction, up_component_of_construction, move hI Finset.subset_union_left up,
        move hI' Finset.subset_union_right up]
  · rw [component_of_construction, component_of_construction, move hI Finset.subset_union_left eval_composed_with_w_nonzero,
        move hI' Finset.subset_union_right eval_composed_with_w_nonzero]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace dft_shift_operator

variable {p m : ℕ}

theorem linear_map_distributes_over_sum_dft_shift_operator_2 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1)))
    (u : A → finsupp_zmod_p_pow p m) :
    teichmuller_rep_eval ι (∑ k, c k • u k) = fun ω => ∑ k, c k * teichmuller_rep_eval ι (u k) ω := by
  funext ω
  let L : finsupp_zmod_p_pow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => teichmuller_rep_eval ι a ω
      map_add' := fun a b => congrFun (probabilistic_independence_bounds.eval_poly_add_gl2_transform_polynomials ι a b) ω
      map_smul' := fun r a => congrFun (probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_2 ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem index_ne_zero_x {A : Type} [Fintype A] (k : A) : decode_node A k ≠ 0 := by
  simp [decode_node]

theorem coefficient_extraction_from_embedding {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • single_finsupp_probabilistic_independence_bounds (j k') : finsupp_zmod_p_pow p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, single_finsupp_probabilistic_independence_bounds, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem dft_weighted_sum_at_zero {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (index_ne_zero_x k).symm]

theorem dft_shift_off_diagonal {a b : ℕ} (u : finsupp_zmod_p_pow p m) (h : b ≠ a) : (elementary_row_equiv a u).1 (single_finsupp_probabilistic_independence_bounds b) = single_finsupp_probabilistic_independence_bounds b := by
  rw [elementary_row_equiv_apply]
  simp [h]

theorem dft_shift_diagonal_identity {a : ℕ} {u : finsupp_zmod_p_pow p m} (h : u a = 1) : (elementary_row_equiv a u).1 (single_finsupp_probabilistic_independence_bounds a) = u := by
  rw [elementary_row_equiv_apply]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem dft_shift_preserves_hyp (a : ℕ) (u : finsupp_zmod_p_pow p m) : map_scalar_mult (elementary_row_equiv a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [map_scalar_mult, Submodule.mem_map, hyperbolic_fixed_point]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((elementary_row_equiv a u).1 x) a = 0
    rw [elementary_row_equiv_apply]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (elementary_row_equiv a u).1 w = w; rw [elementary_row_equiv_apply, hw, zero_smul, add_zero]⟩

theorem dft_shift_zero_preserves_hyp {a : ℕ} {u : finsupp_zmod_p_pow p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    map_scalar_mult (elementary_row_equiv a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [map_scalar_mult, Submodule.mem_map, hyperbolic_fixed_point]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((elementary_row_equiv a u).1 x) 0 = 0
    rw [elementary_row_equiv_apply]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(elementary_row_equiv a (-u)).1 w, ?_, ?_⟩
    · rw [elementary_row_equiv_apply]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (elementary_row_equiv a u).1 ((elementary_row_equiv a (-u)).1 w) = w
      rw [elementary_row_equiv_apply, elementary_row_equiv_apply]
      simp

variable [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem S_eval_eq_G (S : zeta_function_structure D) {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : finsupp_zmod_p_pow p m}
    (hu : is_initial_value u) :
    S.conditional_majorant_definition γ lam ι (to_subspace_family u) = S.G γ (m + 1) (m + 1) (teichmuller_rep_eval ι u) := by
  rw [show to_subspace_family u = span_scaled_element u (m + 1) from (succ_eq_span_singleton_module_map_teichmuller_2 u).symm, S.fg_s_implies_s_eq (component_is_fg _ _), S.lift_of_component hγ hu le_rfl]

end dft_shift_operator

open dft_shift_operator in
theorem assembled_witt_vector_fundamentals_4 : dft_shift_operator := by
  intro modular_system_solvability_result move step_bound_transfer smul_approx_ghost hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : finsupp_zmod_p_pow p m := ∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) with h_val_lt_one_4
  set v' : finsupp_zmod_p_pow p m := ∑ k, c k • single_finsupp_probabilistic_independence_bounds (decode_node A k) with v_def_x
  have boolean_component_weight : v (i l) = 1 := by rw [h_val_lt_one_4, coefficient_extraction_from_embedding, hc]
  have hv' : v' (decode_node A l) = 1 := by rw [v_def_x, coefficient_extraction_from_embedding, hc]
  have extend_apply : ∀ k, Function.extend (decode_node A) (fun k => ι (i k)) id (decode_node A k) =
      ι (i k) :=
    fun k => (decode_node A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : pair_index_type_entropy_decomposition_determinant => (n.1, Function.extend (decode_node A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (decode_node A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [probabilistic_independence_bounds.index_shift_fn, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, h_cov_result, threshold_2⟩ := renaming_permutation_actions.exists_perm_extending_inj_on _ _ inj fun _ _ => rfl
  have sigma_index_shift : ∀ k, σ (probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (decode_node A k)) =
      probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [h_cov_result _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, h_aeval_eq_5, happ, homogeneous_component_preserved_under_move⟩ := size_preserving_perm_gives_renaming σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T threshold_2
  let h : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix := ⟨h₀, ⟨T, h_aeval_eq_5⟩⟩
  have h_homogeneous : ∀ k, probabilistic_independence_bounds.loc_rename h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m)) =
      teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (i k)) := by
    intro k
    funext ω
    simp only [teichmuller_rep_eval, single_finsupp_probabilistic_independence_bounds, probabilistic_independence_bounds.eval_single_basis, probabilistic_independence_bounds.loc_rename, Function.comp_apply, probabilistic_independence_bounds.single_entry_row,
      Function.Embedding.refl_apply]
    rw [← sigma_index_shift k, ← happ (h₀.symm ω)]
    simp
  have group_convolution_form : probabilistic_independence_bounds.loc_rename h (teichmuller_rep_eval (Function.Embedding.refl ℕ) v') = teichmuller_rep_eval ι v := by
    rw [v_def_x, h_val_lt_one_4, linear_map_distributes_over_sum_dft_shift_operator_2, linear_map_distributes_over_sum_dft_shift_operator_2]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h_homogeneous k]
    rfl
  set g : transfer_structure_congruence p m := elementary_row_equiv (decode_node A l) v'
  have hg0 : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 := dft_shift_off_diagonal v' (index_ne_zero_x l).symm
  have hg1 : map_scalar_mult g (hyp 1 0) = hyp 1 0 :=
      dft_shift_zero_preserves_hyp (index_ne_zero_x l) (by rw [v_def_x]; exact dft_weighted_sum_at_zero c)
  have morphism_evaluation_at_points : ∀ k, probabilistic_independence_bounds.loc_rename h (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) =
      Function.update (fun k => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) l (teichmuller_rep_eval ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [dft_shift_diagonal_identity hv', Function.update_self, group_convolution_form]
    · rw [dft_shift_off_diagonal v' ((decode_node A).injective.ne hk), Function.update_of_ne hk, h_homogeneous k]
  have h_mem_z : probabilistic_independence_bounds.uniform_random_variable (fun ω α => Function.update (fun k => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) l
      (teichmuller_rep_eval ι v) α ω) := by
    have := (probabilistic_independence_bounds.index_pairing_independence.lifted_eval_independent_family (Function.Embedding.refl ℕ) g (decode_node A)).loc_rename h
    convert this using 1
    funext ω α
    rw [← morphism_evaluation_at_points α]
    rfl
  refine ⟨lifted_group_action_element R h g (decode_node A l), ⟨step_bound_transfer p W D S U lam m hU hI ok R _ h g l h_mem_z hg0 hg1 morphism_evaluation_at_points,
    smul_approx_ghost modular_system_solvability_result move p W D S U lam m hU hI ok R _ h g l h_mem_z hg0 hg1 morphism_evaluation_at_points⟩, ?_, ?_⟩
  · change h • map_field_element R.hφ (R.X.a g • (R.X.coordinate_cell (decode_node A l)).up) = _
    rw [equivariant_zeta_structure.coordinate_cell_up_is_zeta, R.X.action_on_zeta_equiv g (.inl (Submodule.fg_span_singleton _)), to_subspace_family, map_preserves_span_module_map_teichmuller,
        Set.image_singleton,
      dft_shift_diagonal_identity hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          S_eval_eq_G S ok.pf lam _ (unit_entry_implies_initial_value hv'),
      S_eval_eq_G S ok.pf lam _ (unit_entry_implies_initial_value boolean_component_weight),
          (S.S_G_is ok.pf le_rfl).eqv h _ (single_eval_is_measurable (unit_entry_implies_initial_value hv')), group_convolution_form]
  · change h • map_field_element R.hφ (R.X.a g • (R.X.coordinate_cell (decode_node A l)).eval_composed_with_w_nonzero) = _
    have hneg : h • probabilistic_independence_bounds.indexed_module_construction W {combined_selection p m (Function.Embedding.refl ℕ) (decode_node A l)} =
        probabilistic_independence_bounds.indexed_module_construction W {combined_selection p m ι (i l)} := by
      have e := probabilistic_independence_bounds.partition_block.depends_on_block_move_decomposition (W := W)
          (B := ⟨h, {combined_selection p m (Function.Embedding.refl ℕ) (decode_node A l)}⟩)
        (B' := probabilistic_independence_bounds.partition_block.identity_basis {combined_selection p m ι (i l)}) (by
          show tree_node_tree_pullback_submodule.move h₀ (sqrt_2 _) = tree_node_tree_pullback_submodule.move (1 : Equiv.Perm product_finite_type) (sqrt_2 _)
          rw [(homogeneous_component_preserved_under_move _).2, Finset.image_singleton, tree_node_tree_pullback_submodule.move_one_eq_id_alt]
          exact congrArg (fun n => sqrt_2 ({n} : Finset pair_index_type_entropy_decomposition_determinant)) (sigma_index_shift l))
      simpa [probabilistic_independence_bounds.partition_block.tag_negate, probabilistic_independence_bounds.partition_block.identity_basis] using e
    rw [equivariant_zeta_structure.single_index_downward_eq_zeta, R.X.action_on_zeta_equiv g (.inr (hyp_preserves_fg 1 _)), dft_shift_preserves_hyp,
        R.val _ (.inr (hyp_preserves_fg 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (decode_node A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, probabilistic_independence_bounds.smul_add_2, smul_comm h lam,
      (S.co_is_valid ok.pf lam (m + 1)).eqv h _ (single_eval_is_measurable holds_for_l), h_homogeneous l, hneg]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end
