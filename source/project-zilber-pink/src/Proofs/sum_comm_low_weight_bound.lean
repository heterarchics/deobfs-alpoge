import Proofs.subgroup_projection_fiber
import Proofs.product_multilinear_transfer
import Proofs.reindex_structure_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.U
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure almost_complex_lattice_automorphic.auxiliary_structure_parametric_polynomial_construction_3 Matrix

theorem sum_comm_equiv_swap {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) {α : Type} (x : Fin n → α) (y : Fin n' → α) :
    vec_concat ((Equiv.sumComm _ _).trans e) y x = vec_concat e x y :=
  sum_embedding_ext e (fun a => (sum_elim_inl_inr y x (.inr a)).trans (sum_elim_inl_inr x y (.inl a)).symm) fun a => (sum_elim_inl_inr y x (.inl a)).trans (sum_elim_inl_inr x y (.inr a)).symm
theorem sum_comm_preserves_condition {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : is_product_embedding e) : is_product_embedding ((Equiv.sumComm _ _).trans e) :=
  ⟨fun R _ y x => ext_iff_mulVec.2 fun z => by
    obtain ⟨b, a, rfl⟩ := sumElimReindex_surjective ((Equiv.sumComm _ _).trans e) z
    rw [indicator_eq_sum, block_diag_eq_map, block_diag_mul_vec, sum_comm_equiv_swap, sum_comm_equiv_swap, sum_comm_equiv_swap, product_adjoint_mul_compat h], fun y x => by rw [indicator_eq_sum, sum_comm_equiv_swap, product_domain_iff h, and_comm],
    (product_basepoint_eq h).trans (sum_comm_equiv_swap e _ _).symm⟩
theorem low (v : p_adic_data_structure) : lub_bound_property := fun D E j e C h V p k w m l => by
  have a' := compatible_structure_from_base v (C.base 3 three_pos dvd_rfl).1
  induction j generalizing E with
  | zero => exact fun _ => (Nat.zero_mul k).trans_le (Nat.zero_le _)
  | succ j ih =>
    intro t
    obtain ⟨E₀, e₀, h₀⟩ := matrix_eigenvalue_lattice.nat_poly_bound_growth_bound_predicates D j
    have s := sum_comm_preserves_condition (h₀.prod_card_bound.2 h)
    have b := compatible_structure_canonical_family v (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv ((v.fintype_index E).1 3 three_pos))
    have c : ∀ q : Fin (j + 1) → vec_2 D.n ℝ, reindex_family_via_equiv_structure_transfer_via_reindexing e q = vec_concat ((Equiv.sumComm _ _).trans ((matrix_eigenvalue_lattice.cons_bit e₀).trans e)) (reindex_family_via_equiv_structure_transfer_via_reindexing e₀ (Fin.tail q)) (q 0) :=
      fun q => (matrix_eigenvalue_lattice.reindex_cons_decomposition e₀ e q).trans (sum_comm_equiv_swap _ _ _).symm
    have z := (h.2.1 p).2 fun i => automorphic_forms.complex_factorization.filter_set_subset_of_base w.1 (m i)
    simp only [c] at t z ⊢
    have f := L.projection_satisfies_relation z
    obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := mem_open_map_mul s v (product_relation_base s v) a' b (orbit_closure_of_point_orbit_is_arithmetic f) w
      (fun y u => t (Fin.cons y (Fin.tail p)) (Fin.cases u fun i => m i.succ)) (m 0)
    have matrix_right_inverse : E.sd _ = _ := (b.p_lifts_to_ring _ _ (L.strong_implies_weak_condition f)).2.symm.trans ((congrArg _ g2).trans ((b.p_lifts_to_ring _ _ (L.strong_implies_weak_condition g1)).2.trans (discrete_spectrum_product_decomposition s g1)))
    have matrix_left_inverse : E₀.sd _ ≤ _ := dimension_monotone_in_submodule (point_stabilizer_le_submodule (first_component_preserves_property s g1))
    have unit_shift_lemma := l _ _ (second_component_preserves_property s g1).1 eta2_over_eta3_cubed
    obtain ⟨x1, c0_prime_bound⟩ := (product_domain_iff s _ _).1 z
    have pair_four_eq_neg_2 := point_stabilizer_le_submodule (U := ((E₀.minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing e₀ (Fin.tail p))).prod ⊤).map (matrix_sum_linear_map ℚ _)) ⟨z, by
      rintro _ ⟨a, u, rfl⟩ _ ⟨a', u', rfl⟩
      exact ⟨(_, _), ⟨(L.projection_satisfies_relation x1).2.1 _ u.1 _ u'.1, trivial⟩, (product_adjoint_mul_compat s _ _ _ _).symm⟩,
      L.toR_mem_span_toR.2 fun φ => ⟨(_, _), ⟨L.toR_mem_span_toR.1 (L.projection_satisfies_relation x1).2.2 φ, trivial⟩, (linear_map_commutes_with_pairing φ).symm⟩⟩
    have K_difference_in_span := ih E₀ e₀ h₀ (Fin.tail p) (fun i => m i.succ) fun q u => by
      obtain ⟨γ, i, y, o, r⟩ := t (Fin.cons (p 0) q) (Fin.cases (m 0) u)
      obtain ⟨α, i', β, -, rfl⟩ := (product_relation_base s v γ).1 i
      obtain ⟨y, y', rfl⟩ := sumElimReindex_surjective ((Equiv.sumComm _ _).trans ((matrix_eigenvalue_lattice.cons_bit e₀).trans e)) y
      rw [action_pair_decompose] at r
      exact ⟨α, i', y, ⟨((product_domain_iff s _ _).1 o.1).1, L.real_span_mono.2 (fun a u => (mem_proj_first_iff_exists.1 u).elim fun _ u => (pair_four_eq_neg_2 u).elim fun _ u =>
        ((sum_embedding_injective _ _ _ _).1 u.2).1 ▸ u.1.1) (mem_span_proj_first_iff_exists.2 ⟨_, (congrArg (· ∈ real_span_lie _) (sum_embedding_sub _ _ _ _)).mp o.2⟩)⟩, ((sum_embedding_injective _ _ _ _).1 r).1⟩
    exact (add_one_mul j k).trans_le ((add_le_add (K_difference_in_span.trans matrix_left_inverse) unit_shift_lemma).trans matrix_right_inverse.ge)

end fast_growing_bounds_algebraic.U
