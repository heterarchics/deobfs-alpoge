import Proofs.analytic_lie_extension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem boundedness_of_ratios_implies_composite_bundle (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) : equivalence_invariance_statement := fun g => chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (b.base_data_prop g) (b.spectral_dim_formula g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (D.θ p) (D.θ p') → D.closure_transfer_across_spans p' ⊆ D.closure_transfer_across_spans p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, F_equivalence_transfer (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.ps_val_galois g r M c 𝒯 hg).fin
  have sp : ∀ γ, fixes_low_vectors γ → ∀ p ∈ extended_siegel_domain g r, D.closure_transfer_across_spans (multiplicative_action_instance γ.1 p) = multiplicative_action_instance γ.1 '' D.closure_transfer_across_spans p := fun γ hγ p hp => by
    rw [cell_lifting_data.closure_transfer_across_spans, ← ((approx_trace_zero G l hγ (subalgebra_action_compatibility G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (units_inv l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← action_composition_group_action_height_bounds_2 G l (bounded_element_satisfies_condition l h3) hγ h2.1, ← action_composition_group_action_height_bounds_2 G l hγ (bounded_element_satisfies_condition l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← action_composition_group_action_height_bounds_2 G l (bounded_element_satisfies_condition l h1) hγ h2.1, ← action_composition_group_action_height_bounds_2 G l hγ (bounded_element_satisfies_condition l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ⟨W, a1, F_equivalence_transfer a1.1 a2 hp (frac_ring_poly_relation_is_symmetric e),
    a3, a_le_t_minus_invR_times_J_with_Q, e' ▸ ackermann_bound_by_A⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (frac_ring_poly_relation_is_symmetric e))), fun γ hγ =>
      ⟨(measure_preserving_image_and_measure G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ?_⟩⟩
  have hi := units_inv l hγ
  obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := measure_preserving_image_and_measure G b hg D hi a1.1
  refine ⟨_, bound_iterated a1, ⟨_, a2, action_inv_right G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    a_le_t_minus_invR_times_J_with_Q.trans k_leq_R_bound.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, action_inv_right G l hγ (subset_X hV h.1)]
    exact h.1
  · have h := subset_X a1.1 hT
    have := ackermann_bound_by_A T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((measure_preserving_image_and_measure G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (measure_preserving_image_and_measure G b hg D hγ (cl p hp)).2.2 k_leq_R_bound.symm)

theorem witt_vector_filter_congruence (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (nb : cardinality_bound_from_separation) : spectral_data_statement := fun g => chain_threshold_structure.mono (nb g) fun M _ nb r 𝔲 D V hV ε hε => by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : triplet_structure (g + r) → triplet_structure (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ witness_lie : Lie (g' + r'),
        (∀ T, good_sequence_properties witness_lie (β T) ↔ good_sequence_properties 𝔥 T) ∧ ∀ N, spectral_gap_data 𝔥 N → spectral_gap_data witness_lie N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = box_add_rearrangement 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [box_add_rearrangement]
  refine (nb r 𝔲 D 0 0 V ε hV hε).imp fun C h k N S h1 h2 => h 0 ⟨isSymm_zero, Subsingleton.elim (α := triplet_structure 0) _ _,
    (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ k N S h1 fun p hp => ?_
  obtain ⟨a1, a2, n, a3, 𝔥, T₀, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := h2 p hp
  obtain ⟨γ, bound_iterated, T, k_leq_R_bound, rfl⟩ := iterate_ack_four_le_ack_six.le (element_in_closure _ (y_in _ (subset_X hV a1)))
  obtain ⟨𝔨, card_le_two_pow_T⟩ := exists_equivariant_conjugate G γ 𝔥
  obtain ⟨block_matrix_assembly, -, le_two_pow_T⟩ := approx_trace_zero G l (bounded_element_satisfies_condition l bound_iterated) card_le_two_pow_T
  obtain ⟨-, poly_struct_invariance, p_adic_quotient_comp, -⟩ := le_two_pow_T T k_leq_R_bound.1
  obtain ⟨witness_lie, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (combine_integrals 0) (fun T i j => by simp [e, combine_integrals]) 𝔨
  replace poly_struct_invariance := poly_struct_invariance (a_le_t_minus_invR_times_J_with_Q.kernel_membership_iff_stability.1 k_leq_R_bound)
  refine ⟨a1, a2, witness_lie, (c1 _).2 poly_struct_invariance, c2 _ (counting_function_monotone_in_k (block_matrix_assembly _ ackermann_bound_by_A) a3), fun T' _ h => ?_⟩
  obtain ⟨T', abs_le_one_cases, rfl⟩ := p_adic_quotient_comp.ge (poly_struct_invariance.kernel_membership_iff_stability.2 ((c1 _).1 h))
  exact iterate_ack_four_le_ack_six.ge ⟨γ, bound_iterated, T', a_le_t_minus_invR_times_J_with_Q.equivalence_of_members (a_le_t_minus_invR_times_J_with_Q.kernel_membership_iff_stability.1 k_leq_R_bound) ▸ abs_le_one_cases, rfl⟩
end theta_series_lie_algebra
