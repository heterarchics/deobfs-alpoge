import Proofs.composite_algebraic_frame

open Set bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent

variable {k d n : ℕ}

private lemma no_universal_edge_cover (hW : cocycle_action_axioms) (hF : permutation_cycle_identities) (Q : main_prop_structure k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2))
    (v : Fin k) : ¬ring_like_structure_on_relation (Q.ε u) .univ v := by
  intro frame_derivative_formula
  have h_extra_13 : is_transitive_swap_config (Q.ε u) := (Q.edges u).1
  have cubic_diophantine_bound_for_helper_fn : ∀ w, ring_like_structure_on_relation (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := h_extra_13.2 v w
    obtain ⟨n, hn, hn1⟩ := frame_derivative_formula
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have h_offset_bound : transport_vertex (Q.ε u) v (involution_of_finset .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (involution_of_finset .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (involution_of_finset .univ ^ n)).1 (involution_of_finset .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (involution_of_finset .univ ^ m)).1 (involution_of_finset .univ ^ n)).2
    rw [h_offset_bound, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ h_extra_13.1).2 cubic_diophantine_bound_for_helper_fn
  have hc : 0 < orbit_cardinality (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold orbit_cardinality
    have : Nonempty (Quot fun v w => transport_vertex (Q.ε u) v (involution_of_finset (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.genus_2
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma exists_order_homomorphism_compatibility (hE : equivariance_property_resolution_approximation_system) (Q : extended_frame_structure k d n) (u : approximation_conditions_one_point_action_gl_transform k (d + 2) n) :
    ∃ π : Order.involution_group (d + n + 2) →* Order.involution_group (d + 2),
      (∀ S, π (involution_of_finset S) = involution_of_finset {i | Q.j u i ∈ S}) ∧
      ∀ v g, transport_vertex (Q.ε u.def_X) v (π g) = transport_vertex (Q.ε' u) v g ∧
        minimal_poly_product (Q.ε u.def_X) v (π g) = π (minimal_poly_product (Q.ε' u) v g) := by
  obtain ⟨π, _σ, he_witness_3, h_obtain_last, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, frame_derivative_formula⟩ := hE d (d + n) (Fin k) (Q.j u) (Q.ε u.def_X) (Q.ε' u) (Q.extend u)
  exact ⟨π, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, fun v g => (frame_derivative_formula v).1 g⟩

open Classical in
theorem composite_conditions_imply_continuity : composite_algebraic_reduced_and_analytic_imply_continuity_partition := by
  intro forall_transfer type_instance_cocycle_weight_difference_3 implies_analytic_separable k d n Q
  refine ⟨?_, fun u => ?_⟩
  · have hQ := (implies_analytic_separable k (d + 2) n (d + n + 2) Q.pos (by omega)).1
    refine continuous_induced_rng.2 ?_
    have heq : (Subtype.val ∘ Q.all) = (pair_multiset_count (d + n + 2)) ∘ Subtype.val := by
      funext u
      exact Q.all_eq u
    rw [heq]
    exact (continuousOn_univ.mp hQ.continuousOn).comp continuous_subtype_val
  obtain ⟨π, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hπ⟩ := exists_order_homomorphism_compatibility type_instance_cocycle_weight_difference_3.erase Q u
  have h_extra_13 : is_transitive_swap_config (Q.ε u.def_X) := (Q.edges u.def_X).1
  have huniv : π (involution_of_finset .univ) = involution_of_finset .univ := by
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    congr 1
    ext i
    simp
  have kernel_nonzero : ∀ v, ¬ring_like_structure_on_relation (Q.ε u.def_X) .univ v :=
    no_universal_edge_cover forall_transfer.valuation_subring_conditions_hold.apply_swaps_along_list forall_transfer.valuation_subring_conditions_hold.prop_chain_5 Q.tomain_prop_structure u.def_X
  refine ⟨fun v w => ?_, fun v => ⟨kernel_nonzero v, ?_⟩, fun a b h v hadm => ?_⟩
  · obtain ⟨m, hm⟩ := h_extra_13.2 v w
    exact ⟨m, by rw [← (hπ v _).1, map_pow, huniv, hm]⟩
  · rintro ⟨m, hm0, hm⟩
    exact kernel_nonzero v ⟨m, hm0, by rw [← huniv, ← map_pow, (hπ v _).2, hm, map_one]⟩
  · have hM := (Q.edges u.def_X).2.2 a b h v hadm
    refine hM.trans ?_
    rw [← (hπ v _).1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    congr 2
    ext i
    simp [braid_monodromy_data.at, Q.branch u i]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
