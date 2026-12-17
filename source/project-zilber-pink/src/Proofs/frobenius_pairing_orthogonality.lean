import Proofs.galois_orbit_membership_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem relation_symmetric_algebraic_bounds_and_galois_orbit_estimates {u u' : ℕ → sq_matrix D.n ℤ} (h : unit_congruence_pair D u u') : unit_congruence_pair D u' u :=
  ⟨fun N N' a b => (h.galois_equivariant_pair_implies_approx_sequence N N' a b).symm, fun N a x => (h.commutator_x N a x).symm, fun N a => (h.inv N a).symm⟩

theorem span_orthogonality_characterization {t z : vec_2 D.n ℚ} : z ∈ D.exists_commute (Submodule.span ℚ {t}) ↔ ad D.L ℚ z *ᵥ t = 0 := by
  rw [mem_iff_ad_zero, ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
  refine ⟨fun h => h t (Submodule.mem_span_singleton_self t), fun h x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, h, smul_zero]

theorem pairing_compatibility_with_map (a b : vec_2 D.n ℤ) : fixed_subfield_def D (cast_vec_int_to_rat a) (cast_vec_int_to_rat b) = (fixed_subfield_def D a b : ℤ) := by
  simp [fixed_subfield_def, cast_vec_int_to_rat, transpose_relation, mulVec, dotProduct]

theorem auxiliary_main (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (k : K) (span_of_algebra_map_image : frobenius_lift_framework) (c1 : zero_sum_existence) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (pc : expressible_by_small_circuit) (specialized_chart_implication : pair_transition_existence) (cartan_element_bracket_action : relation_preservation_under_U) : iterated_tower_bounds := by
  intro D C σ y u U t y₁ m sc_inv_lam_pow_c hw p
  obtain ⟨U', -, a1, a2, -, a3⟩ := matrix_entry_bound_conjTranspose D (transfer_from_class C) σ y y u U (c1 D C) m sc_inv_lam_pow_c
  obtain ⟨u', unit_of_not_dvd, -⟩ := (m0 D (transfer_from_class C) σ y y u m).1
  have wronskian_growth_bound := cartan_element_bracket_action D C σ y u U m sc_inv_lam_pow_c
  obtain rfl : U = U' := by
    have b := (k D u u' unit_of_not_dvd _ _ ((k D u u' unit_of_not_dvd U U' a1).2.1 U U wronskian_growth_bound).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x, hx, v, mv, a_le_t_minus_invR_times_J_with_Q⟩ := a3 y₁ hw
  have matrix_map_subtype : perm_agreeing_below v U U := fun N hN a ha => by
    obtain ⟨γ, hγ, e1, e2⟩ := a_le_t_minus_invR_times_J_with_Q N hN
    obtain ⟨b, hb, g_inverse_lipschitz⟩ := wronskian_growth_bound N hN a ha
    refine ⟨γ.1 *ᵥ b, (c2 D U y γ hγ sc_inv_lam_pow_c e1).1.le ⟨_, hb, (bounded_lattice_approximation.embedding_mul_vec _ _).symm⟩, fun i => ?_⟩
    rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
    refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
    · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
    · exact Finset.dvd_sum fun j _ => (g_inverse_lipschitz j).mul_left _
  obtain ⟨v', index_map_apply, -⟩ := (m0 D (transfer_from_class C) σ y₁ x v mv).1
  obtain ⟨l1, choice_q_H_pi_bound, -⟩ := span_of_algebra_map_image D v v' index_map_apply
  have hd := fun a h => specialized_chart_implication D (transfer_from_class C) σ y₁ x v a (pc D D C C) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (ad_self_zero _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', x, v, hx, mv, ⟨(l1 _ _ lt).2.2.2.1 U U matrix_map_subtype p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : perm_agreeing_below v (Submodule.span ℚ {cast_vec_int_to_rat t}) (Submodule.span ℚ {cast_vec_int_to_rat t'}) := choice_q_H_pi_bound _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (relation_symmetric_algebraic_bounds_and_galois_orbit_estimates index_map_apply) _ _ ((k D v' v (relation_symmetric_algebraic_bounds_and_galois_orbit_estimates index_map_apply) U U ((k D v v' index_map_apply U U matrix_map_subtype).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' index_map_apply _ _ d1).2.2.2.1).1).1
    have d3 : perm_agreeing_below v (U ⊓ D.exists_commute (Submodule.span ℚ {cast_vec_int_to_rat t})) (U ⊓ D.exists_commute (Submodule.span ℚ {cast_vec_int_to_rat t'}) ⊓ D.exists_commute (D.minimal_sub_object x)) :=
      choice_q_H_pi_bound _ _ fun b hb => by
        have e := span_orthogonality_characterization.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 U U matrix_map_subtype hb.1, span_orthogonality_characterization.2 ?_⟩, (membership_iff_algebraic_bounds_and_galois_orbit_estimates hx.1).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have D4_vec_mul_injective := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' index_map_apply _ _ d3).1)
    exact (membership_iff_algebraic_bounds_and_galois_orbit_estimates hx.1).1 (D4_vec_mul_injective.ge ⟨ha, span_orthogonality_characterization.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [pairing_compatibility_with_map, pairing_compatibility_with_map] at this
    exact_mod_cast this.symm

end almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
