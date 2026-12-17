import Proofs.orbit_symmetry_extension

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.Indep
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds bounded_height_framework.E.ultraproduct_transfer_framework

def lift_to_over_mk (I : Finset pair_index_type_entropy_decomposition_determinant) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) (ω : product_finite_type) : product_finite_type :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

theorem extend_default_is_identity (I : Finset pair_index_type_entropy_decomposition_determinant) (ω : product_finite_type) : lift_to_over_mk I (coordinate_projection_probabilistic_independence_bounds I ω) ω = ω :=
  funext fun n => by
    unfold lift_to_over_mk
    split_ifs with h
    · rfl
    · rfl

theorem indep_recover_omega {I : Finset pair_index_type_entropy_decomposition_determinant} {t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))} {ω : product_finite_type} (h : coordinate_projection_probabilistic_independence_bounds I ω = t) :
    lift_to_over_mk I t ω = ω := h ▸ extend_default_is_identity I ω

theorem indep_dep_on_complement {Γ : Type} {E : product_finite_type → Γ} {I K : Finset pair_index_type_entropy_decomposition_determinant}
    (hE : DependsOn E ((I ∪ K : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant)) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) :
    DependsOn (fun ω => E (lift_to_over_mk I t ω)) (K : Set pair_index_type_entropy_decomposition_determinant) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold lift_to_over_mk
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

theorem indep_fiber_nonempty (I : Finset pair_index_type_entropy_decomposition_determinant) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))) :
    0 < probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t) :=
  independent_family_measure.card_pos_of_mem ((independent_family_measure.reindex_is_local I).comp (· = t)) (ω := embedding_difference_extension I t) (independent_family_measure.reindex_roundtrip I t)

theorem independence_transfer_main : independence_transfer_property := by
  intro Γ E I K K' g w_param k_subset_k' not_indep_x hex hind
  classical
  have hIK : Disjoint I K := w_param.mono_right Finset.subset_union_left
  have indep_transfer_2 : loc_rename g (coordinate_projection_probabilistic_independence_bounds I) = coordinate_projection_probabilistic_independence_bounds I :=
    probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint (probabilistic_independence_bounds.related_by_perm_on_finset.renaming hex).1 w_param.symm (independent_family_measure.reindex_depends_on I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      DependsOn (fun ω => E (lift_to_over_mk I t ω) = b) (K : Set pair_index_type_entropy_decomposition_determinant) := fun b t =>
    independent_family_measure.depends_on_composition (indep_dep_on_complement not_indep_x t) (independent_family_measure.relation_composition_right _ (· = b))
  have h_mu_prop_2 : ∀ (a : Γ) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      DependsOn (loc_rename g fun ω => E (lift_to_over_mk I t ω) = a) (K' : Set pair_index_type_entropy_decomposition_determinant) := fun a t => by
    have := probabilistic_independence_bounds.related_by_perm_on_finset.depends_on_renaming_transfer hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (lift_to_over_mk I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have fderiv_input : ∀ t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant)),
      DependsOn (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t) (I : Set pair_index_type_entropy_decomposition_determinant) := fun t =>
    independent_family_measure.depends_on_composition (independent_family_measure.reindex_depends_on I) (independent_family_measure.relation_composition_right _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      probability_x (fun ω => E (lift_to_over_mk I t ω) = b) = probability_x (fun ω => E ω = b) := fun b t => by
    have h1 : probability_x (fun ω => E ω = b ∧ coordinate_projection_probabilistic_independence_bounds I ω = t) = probability_x (fun ω => E ω = b) * probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t) :=
      hind.2.2 b t
    have h2 : probability_x (fun ω => E ω = b ∧ coordinate_projection_probabilistic_independence_bounds I ω = t) =
        probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t) * probability_x (fun ω => E (lift_to_over_mk I t ω) = b) := by
      rw [← independent_family_measure.measure_independent_events (fderiv_input t) (hB b t) hIK]
      exact independent_family_measure.prob_congr_modular_update_probability_2 fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [indep_recover_omega x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [indep_recover_omega x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (indep_fiber_nonempty I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t ∧ (loc_rename g E ω = a ∧ E ω = b)) =
        probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t) * (probability_x (fun ω => E ω = a) * probability_x (fun ω => E ω = b)) := fun a b t => by
    have h_depends_on_2 : DependsOn (fun ω => E (lift_to_over_mk I t ω) = b ∧ loc_rename g (fun ω => E (lift_to_over_mk I t ω) = a) ω)
        ((K ∪ K' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (h_mu_prop_2 a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t ∧ (loc_rename g E ω = a ∧ E ω = b)) =
        probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t ∧ (E (lift_to_over_mk I t ω) = b ∧ loc_rename g (fun ω => E (lift_to_over_mk I t ω) = a) ω)) := by
      refine independent_family_measure.prob_congr_modular_update_probability_2 fun ω => and_congr_right fun x => ?_
      have x' : coordinate_projection_probabilistic_independence_bounds I (g.1.symm ω) = t := (congrFun indep_transfer_2 ω).trans x
      have s1 : (loc_rename g E ω = a) ↔ loc_rename g (fun ω => E (lift_to_over_mk I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (lift_to_over_mk I t (g.1.symm ω)) = a
        rw [indep_recover_omega x']
      rw [s1, indep_recover_omega x, and_comm]
    rw [e1, independent_family_measure.measure_independent_events (fderiv_input t) h_depends_on_2 w_param,
      independent_family_measure.measure_independent_events (hB b t) (h_mu_prop_2 a t) k_subset_k'.symm,
      measure_invariant_under_reindexing g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (probability_x fun ω => E ω = b)]
  have h_local_analytic_frac : ∀ a b : Γ, Loc (fun ω => loc_rename g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.loc_rename g).computable_pair_computable_function_closure_5_2 hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have pair_multiset_count : ∀ a b : Γ, probability_x (fun ω => loc_rename g E ω = a ∧ E ω = b) =
      probability_x (fun ω => E ω = a) * probability_x (fun ω => E ω = b) := fun a b => by
    rw [← independent_family_measure.probability_fiber_decomposition (independent_family_measure.reindex_is_local I) (h_local_analytic_frac a b) (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      independent_family_measure.card_sum_equals_one (independent_family_measure.reindex_is_local I) fun _ => Finset.mem_univ _, one_mul]
  have poly_grade : ∀ a : Γ, probability_x (fun ω => loc_rename g E ω = a) = probability_x (fun ω => E ω = a) := fun a =>
    measure_invariant_under_reindexing g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.loc_rename g, hind.1, fun a b => by rw [pair_multiset_count, poly_grade]⟩,
    (hind.1.loc_rename g).computable_pair_computable_function_closure_5_2 hind.1, independent_family_measure.reindex_is_local I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : probability_x (fun ω => probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (loc_rename g E) E ω = (a, b) ∧ coordinate_projection_probabilistic_independence_bounds I ω = t) =
      probability_x (fun ω => coordinate_projection_probabilistic_independence_bounds I ω = t ∧ (loc_rename g E ω = a ∧ E ω = b)) :=
    independent_family_measure.prob_congr_modular_update_probability_2 fun ω => by rw [Prod.ext_iff, and_comm]
  have eval_rename_sum_inr_eq_aeval_map : probability_x (fun ω => probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (loc_rename g E) E ω = (a, b)) = probability_x (fun ω => loc_rename g E ω = a ∧ E ω = b) :=
    independent_family_measure.prob_congr_modular_update_probability_2 fun ω => Prod.ext_iff
  rw [e2, eval_rename_sum_inr_eq_aeval_map, triple, pair_multiset_count, mul_comm]

theorem isometric_orbit_distance_equality_main : isometric_orbit_distance_equality_axioms_hypotheses_approximation_properties_2 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : vector_disagreement_negligible (loc_rename g E) (loc_rename g' E) := fun c =>
    (independent_family_measure.local_transform_preserves_independence h1.2.1 g c).trans (independent_family_measure.local_transform_preserves_independence h1.2.1 g' c).symm
  obtain ⟨γ, h_gamma_bound_4, bounded_shift_3⟩ := independent_family_measure.congruence_pair_local (h1.1.computable_pair_computable_function_closure_5_2 h1.2.1) (h2.1.computable_pair_computable_function_closure_5_2 h2.2.1)
    (independent_family_measure.independent_pair_equivalence h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ bounded_shift_3
  have hk : loc_rename (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun h_gamma_bound_4 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have h_n : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, h_n]

theorem independence_transfer_implies_distance : axioms_and_hypotheses_imply_independence_transfer := fun _ _ => independence_transfer_main

theorem independence_transfer_implies_distance_variant : axioms_and_hypotheses_imply_isometric_orbit_distance_equality := fun _ _ => isometric_orbit_distance_equality_main

end bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.Indep
