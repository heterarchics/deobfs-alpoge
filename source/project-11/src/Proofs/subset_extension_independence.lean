import Proofs.group_action_approx_independence

noncomputable section
namespace multivariate_polynomial_homogeneous.group_action_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

private def extend_function_on_subset (I : Finset pair_index_type_entropy_decomposition_determinant) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) (ω : product_finite_type) :
    product_finite_type :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

private theorem reindex_recover_original {I : Finset pair_index_type_entropy_decomposition_determinant} {t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))}
    {ω : product_finite_type} (h : coordinate_projection_probabilistic_independence_bounds I ω = t) : extend_function_on_subset I t ω = ω := by
  subst h
  funext n
  unfold extend_function_on_subset
  split_ifs <;> rfl

private theorem depends_on_reindex_group_action_approximation {Γ : Type} {E : product_finite_type → Γ} {I K : Finset pair_index_type_entropy_decomposition_determinant}
    (hE : DependsOn E ((I ∪ K : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant))
    (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) :
    DependsOn (fun ω => E (extend_function_on_subset I t ω)) (K : Set pair_index_type_entropy_decomposition_determinant) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold extend_function_on_subset
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

private theorem fiber_of_reindex_nonempty (I : Finset pair_index_type_entropy_decomposition_determinant) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) :
    0 < probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t) :=
  independent_family_measure.card_pos_of_mem ((independent_family_measure.reindex_is_local I).comp (· = t)) (ω := extend_fin_fun I t)
    (independent_family_measure.reindex_roundtrip I t)

theorem independence_preserved_under_twisting : indep_twist_prop := by
  intro Γ E I K K' g w_param k_subset_k' not_indep_x hex hind
  classical
  have hIK : Disjoint I K := w_param.mono_right Finset.subset_union_left
  have h_sum_bound_4 : loc_rename g (coordinate_projection_probabilistic_independence_bounds I) = coordinate_projection_probabilistic_independence_bounds I :=
    Renaming.renaming_fixes_disjoint (related_by_perm_on_finset.renaming hex).1 w_param.symm (independent_family_measure.reindex_depends_on I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      DependsOn (fun ω => E (extend_function_on_subset I t ω) = b) (K : Set pair_index_type_entropy_decomposition_determinant) := fun b t =>
    independent_family_measure.depends_on_composition (depends_on_reindex_group_action_approximation not_indep_x t)
      (independent_family_measure.relation_composition_right _ (· = b))
  have hgB : ∀ (a : Γ) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      DependsOn (loc_rename g fun ω => E (extend_function_on_subset I t ω) = a) (K' : Set pair_index_type_entropy_decomposition_determinant) := fun a t => by
    simpa using related_by_perm_on_finset.depends_on_renaming_transfer hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (extend_function_on_subset I t ω) = a) (by simpa using hB a t)
  have hT : ∀ t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant)),
      DependsOn (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t) (I : Set pair_index_type_entropy_decomposition_determinant) := fun t =>
    independent_family_measure.depends_on_composition (independent_family_measure.reindex_depends_on I)
      (independent_family_measure.relation_composition_right _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      probability_x (fun ω => E (extend_function_on_subset I t ω) = b) = probability_x (fun ω => E ω = b) := fun b t => by
    have h : probability_x (fun ω => E ω = b ∧ coordinate_projection_probabilistic_independence_bounds I ω = t) =
        probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t) * probability_x (fun ω => E (extend_function_on_subset I t ω) = b) := by
      rw [← independent_family_measure.measure_independent_events (hT t) (hB b t) hIK]
      exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω =>
        ⟨fun ⟨e, x⟩ => ⟨x, by rwa [reindex_recover_original x]⟩,
          fun ⟨x, e⟩ => ⟨by rwa [reindex_recover_original x] at e, x⟩⟩
    exact mul_left_cancel₀ (fiber_of_reindex_nonempty I t).ne'
      (h.symm.trans ((hind.2.2 b t).trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t ∧ (loc_rename g E ω = a ∧ E ω = b)) =
        probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t) * (probability_x (fun ω => E ω = a) * probability_x (fun ω => E ω = b)) :=
      fun a b t => by
    have hKK' : DependsOn (fun ω => E (extend_function_on_subset I t ω) = b ∧
        loc_rename g (fun ω => E (extend_function_on_subset I t ω) = a) ω) ((K ∪ K' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
      fun ω ω' e =>
        congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
          (hgB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have partial_substitution_alg_hom : probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t ∧ (loc_rename g E ω = a ∧ E ω = b)) =
        probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t ∧
          (E (extend_function_on_subset I t ω) = b ∧ loc_rename g (fun ω => E (extend_function_on_subset I t ω) = a) ω)) := by
      refine independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_congr_right fun x => ?_
      have x' : coordinate_projection_probabilistic_independence_bounds I (g.1.symm ω) = t := (congrFun h_sum_bound_4 ω).trans x
      have hg : (loc_rename g E ω = a) ↔ loc_rename g (fun ω => E (extend_function_on_subset I t ω) = a) ω := by
        change E (g.1.symm ω) = a ↔ E (extend_function_on_subset I t (g.1.symm ω)) = a
        rw [reindex_recover_original x']
      rw [hg, reindex_recover_original x, and_comm]
    rw [partial_substitution_alg_hom, independent_family_measure.measure_independent_events (hT t) hKK' w_param,
      independent_family_measure.measure_independent_events (hB b t) (hgB a t) k_subset_k'.symm,
      measure_invariant_under_reindexing g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (probability_x fun ω => E ω = b)]
  have pair_multiset_count : ∀ a b : Γ, probability_x (fun ω => loc_rename g E ω = a ∧ E ω = b) =
      probability_x (fun ω => E ω = a) * probability_x (fun ω => E ω = b) := fun a b => by
    have h_local_analytic_frac : Loc (fun ω => loc_rename g E ω = a ∧ E ω = b) :=
      ((hind.1.loc_rename g).shifted_pair hind.1).comp fun x => x.1 = a ∧ x.2 = b
    rw [← independent_family_measure.probability_fiber_decomposition (independent_family_measure.reindex_is_local I) h_local_analytic_frac (s := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      independent_family_measure.card_sum_equals_one (independent_family_measure.reindex_is_local I) fun _ => Finset.mem_univ _, one_mul]
  have law : ∀ a : Γ, probability_x (fun ω => loc_rename g E ω = a) = probability_x (fun ω => E ω = a) := fun a =>
    measure_invariant_under_reindexing g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.loc_rename g, hind.1, fun a b => by rw [pair_multiset_count, law]⟩,
    (hind.1.loc_rename g).shifted_pair hind.1, independent_family_measure.reindex_is_local I, fun ⟨a, b⟩ t => ?_⟩
  have h_lift_preserves_pair : probability_x (fun ω => shifted_pair (loc_rename g E) E ω = (a, b) ∧ coordinate_projection_probabilistic_independence_bounds I ω = t) =
      probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t ∧ (loc_rename g E ω = a ∧ E ω = b)) :=
    independent_family_measure.prob_congr_modular_update_probability_2 fun ω => by rw [Prod.ext_iff, and_comm]
  have h_conj_form_structure : probability_x (fun ω => shifted_pair (loc_rename g E) E ω = (a, b)) =
      probability_x (fun ω => loc_rename g E ω = a ∧ E ω = b) :=
    independent_family_measure.prob_congr_modular_update_probability_2 fun ω => Prod.ext_iff
  rw [h_lift_preserves_pair, h_conj_form_structure, triple, pair_multiset_count, mul_comm]

theorem distance_invariance_under_stabilizer_twists : dist_invariance_prop := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have law : vector_disagreement_negligible (loc_rename g E) (loc_rename g' E) := fun c =>
    (independent_family_measure.local_transform_preserves_independence h1.2.1 g c).trans (independent_family_measure.local_transform_preserves_independence h1.2.1 g' c).symm
  obtain ⟨γ, hγ, h_complexity⟩ := independent_family_measure.congruence_pair_local (h1.1.shifted_pair h1.2.1) (h2.1.shifted_pair h2.2.1)
    (independent_family_measure.independent_pair_equivalence h1 h2 law fun _ => rfl)
  have hk : loc_rename (g'⁻¹ * γ * g) E = E := by
    funext ω
    change E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine (congrFun hγ (g'.1 ω)).trans ?_
    change E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have h_n : γ • g • w = g' • w := by
    simpa [mul_smul] using congrArg (g' • ·) (hfix _ hk)
  rw [← dist_smul γ w (g • w), hfix γ h_complexity, h_n]

end multivariate_polynomial_homogeneous.group_action_approximation
