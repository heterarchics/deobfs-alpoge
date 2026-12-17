import Proofs.equiv_adjoint_intertwining

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic

theorem mul_preservation (m0 : galois_analytic_division_framework) (trace_divisibility_and_approximation : linear_map_compatibility_condition_transfer_structure_congruence_2) (sp : step_2_commutator_property) (hx : compatibility_of_orbit_translations) (to_onnf_abbrev : tensor_compatibility_under_direct_sum) (comm : commutant_extension_with_group_action) : tensor_extension_with_matrix_compatibility := by
  intro D D' T T' σ α y y' y'' u v pa h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  have hd : ∀ a ∈ D.exists_commute U, ∀ x ∈ D'.X, spectral_sl2_analytic D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := (equiv_implies_bijective_and_image_containment h).2 q
    exact equiv_preserves_membership_equivalence_block_matrix_properties h.2.2.1 ((c' a).1 p z s)
  obtain ⟨β, log_house, rk, li, -, z, r⟩ := index_type_constructor m0 trace_divisibility_and_approximation hx to_onnf_abbrev pa h.2.2 m m' c c' t fun a p => ⟨_, membership_implies_relation_equivalence_block_matrix_properties m' (hd a p)⟩
  obtain ⟨-, a', -, wronskian_growth_bound, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, matrix_map_subtype, -⟩ := T'.wf _ _ _ _ m'
  obtain ⟨β', i, -⟩ := full_rank_square_matrix_invertible (rk.trans h.1) h.2.1
  have e : y'' = map_to_real_x β *ᵥ y' := sub_eq_zero.1 (ad_trivial_kernel D'.mem (matrix_bilinear_form_injective fun s x => by
    rw [show _ *ᵥ x = 0 from ad_real_span_closure (W := ⊥) (fun x _ => ?_) x mem_real_span_top, zero_mulVec]
    obtain ⟨a, p, b, q, f⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := β' *ᵥ x)))
    have g : α *ᵥ b = β *ᵥ b := embedding_rat_injective (by
      rw [← (equiv_iff_gen_eq matrix_map_subtype).1 (membership_implies_relation_equivalence_block_matrix_properties m' (hd b q)), ← rat_matrix_mul_vec_embedding, mulVec_mulVec, (equiv_iff_rational_matrix_eq wronskian_growth_bound matrix_map_subtype).1 li, ← mulVec_mulVec,
        (equiv_iff_gen_eq wronskian_growth_bound).1 (membership_implies_relation_equivalence_block_matrix_properties m ((c' b).1 q)), rat_matrix_mul_vec_embedding])
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, ← f, mulVec_add, coe_add_2, mulVec_add, show _ *ᵥ int_to_rat_coe _ = 0 from z a p, ad_subtractive_simultaneous_diagonalization_lie,
      sub_mulVec, show _ *ᵥ int_to_rat_coe _ = 0 from equiv_preserves_membership_equivalence_block_matrix_properties log_house ((c' b).1 q y' a'), ← g, show _ *ᵥ int_to_rat_coe _ = 0 from hd b q y'' b', sub_zero,
      add_zero]
    exact zero_mem _))
  obtain ⟨hb, r⟩ := r e
  have iso : D.matroid_isomorphism D' β := ⟨rk.trans h.1, h.2.1, hb⟩
  refine ⟨β, iso, li, e, fun M p => ?_⟩
  obtain ⟨M', p', d, k⟩ := (comm D D' β iso).2 (3 * M) (by omega)
  have d3 : 3 ∣ M' := (Dvd.intro _ rfl).trans d
  refine ⟨M', p', fun x x' q => ?_⟩
  obtain ⟨x₁, q_bracket_bound, pm_identity⟩ := r M' p' x (T.wf _ _ _ _ q.choose_spec.1).1
  obtain ⟨γ, g, _, rfl, rfl⟩ := (((m0 D T σ y y' u m).2.2.2 M' x x₁ p' d3 q_bracket_bound).2 x x' q).1 (bounded_lattice_approximation.subset_of_saturation _ _ rfl)
  obtain ⟨γ', g', f⟩ := k γ g
  obtain ⟨w, n, s⟩ := ((m0 D' T' σ _ _ v m').2.2.2 M' _ _ p' d3 pm_identity).1 M ((Dvd.intro_left _ rfl).trans d)
  obtain ⟨g1, g2⟩ := ((field_property_instance D' _).1 γ').1 g'
  rw [← bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, mulVec_mulVec, ← rat_det_mul, ← f, rat_det_mul, ← mulVec_mulVec, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding]
  refine ⟨_, ((m0 D' T' σ _ _ w n).2.2.1 γ' (((field_property_instance D' 3).1 γ').2 ⟨g1, approx_cong_of_dvd (Dvd.intro _ rfl) g2⟩)).1, ?_⟩
  rw [← one_mul (v M)]
  exact approx_cong_mul (approx_cong_of_dvd (Dvd.intro_left _ rfl) g2) s

end almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
