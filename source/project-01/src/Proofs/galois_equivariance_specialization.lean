import Proofs.theta_abelian_heights
import Proofs.posdef_quadratic_lift
import Proofs.trace_conjugation_lemma
import Proofs.symplectic_lattice_geometry
set_option autoImplicit false

open theta_abelian_variety_heights.P.lattice_symplectic_injectivity Matrix Module in
theorem theta_abelian_variety_heights.P.galois_equivariance_under_specialization (main_implication_5 : theta_abelian_variety_heights.galois_equivariance_property_theta_abelian_variety_heights) (numeral_result : complex_torus_lattice.order_bound_under_map) (G_is_well_defined : complex_torus_lattice.dual_lattice_covering_bound) (proj_comp_distrib : complex_torus_lattice.invariant_diagonal_intersection) (uniform_approximation_bound_from_weight : complex_torus_lattice.approximation_bound_from_weight) (adj : complex_torus_lattice.list_extension_degree_bound)
    (nm : complex_torus_lattice.ackermann_growth_bounds_3) : theta_abelian_variety_heights.subgroup_closure_property := by
  intro h e W c ε θ ex_mem_degree_sum k fd lv y hy hl
  obtain ⟨a, rfl⟩ := lattice_preserving_maps_are_realized y hl
  rcases h with _ | n
  · rw [Subsingleton.elim (matrix_to_nested_list a) 0]
    exact zero_mem _
  obtain ⟨R, sc, hb⟩ := nm.2.2 n
  have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
  have s : W ∈ matrix_quadratic_form_bounds.symm_implies (n + 1) := ex_mem_degree_sum.sg
  have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
  have g := gen numeral_result G_is_well_defined proj_comp_distrib uniform_approximation_bound_from_weight adj nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
    (lift_to_over_mk ex_mem_degree_sum k fun s N n0 => (lv s N n0).imp fun U u =>
      ⟨u.1, fun a ha => (main_implication_5 _ e W c ε θ ex_mem_degree_sum k lv).2 s N U a n0 u.1 u.2.1 ha⟩) a (independent_family_Z s hy)
  rw [← q.finrank_eq] at g
  have d0 : 0 < finrank ℚ k := finrank_pos
  have hC : complex_torus_lattice.power_sum_product_bound 99 R (finrank ℚ k) ≤ (2 * finrank ℚ k) ^ ack 7 (n + 1) :=
    (hb _ d0).trans (le_of_le_default 5 n _ (Nat.le_add_right 3 2) d0)
  generalize complex_torus_lattice.power_sum_product_bound 99 R (finrank ℚ k) = X at g hC
  generalize (2 * finrank ℚ k) ^ ack 7 (n + 1) = C at hC ⊢
  refine (AddSubgroup.closure_le (AddSubgroup.comap integral_linear_map_additive_hom (AddSubgroup.closure
    {y' | theta_abelian_variety_heights.good_intermediate_field W W C y' ∧ ∀ l ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _, y' l ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _}))).2
    (fun b hb => AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨?_, preserves_lattice b⟩)) g
  obtain ⟨N, hN⟩ := commuting_matrix_complex_lift (complex_torus_lattice.P.polarization_and_intertwining_lift.mul_toC_eq_negI_smul s) (matrix_injective_on_positive_cone s) matrix_inverse_identity_lattice_symplectic_injectivity hb.1
  have pd := ((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds _).1 W s).2.2.1
  refine ⟨N, bounded_cover_monotone s hb.1 hN fun x => (product_upper_set pd (quadratic_form_identity_with_commutation s hb.1) x).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have t := hb.2.trans (Nat.cast_le.2 hC)
    generalize J (Fin (n + 1)) ℤ * (bᵀ * -J (Fin (n + 1)) ℤ * b) = M at t
    have : (complex_torus_lattice.integer_matrix_cocycle ℝ M).trace = (M.trace : ℤ) := by simp only [trace, diag, map_apply, Int.cast_sum]
    rw [this]
    exact_mod_cast t
  · simpa using pd.posSemidef.dotProduct_mulVec_nonneg x
