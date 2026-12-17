import Proofs.padic_bound_composition
import Proofs.lattice_determinant_transfer
import Proofs.lie_algebra_det_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
open almost_complex_lattice_automorphic Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent Function
open W (irreducibility_and_nonzero theta_functoriality derivation_as_end integrality_conditions_main)
open matrix_determinant_diophantine_approximation (map_int_to_rat poly_degree_bound_structure filtration_pair domain_regular_axiom)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V group_action_preserves_subset)
open gl_scaling_invariance (base_three_property_automorphism_valuation_transfer ring_hom_agreement_on_vanishing_elements nat_poly_bound_growth_bound_predicates filter_mul_step A_factorial_bound)
variable {F : ℕ → ℕ} {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {N : ℕ} {v : sq_matrix D.n ℤ}

theorem existence_of_commuting_projection (p : φᵀ * transpose_relation D.L ℚ * (φ * ψ) = φᵀ * transpose_relation D.L ℚ) (triangular_action_conditions : 0 < N) (e : v.map (Int.cast : ℤ → ℚ) = (N : ℚ) • (φ * ψ)) {η : gl_int D.n}
    (a : preserves_structure D.L D.y₀ η) : D.projection_structure_step_filtration_projection ((pullback_cone_from_matrix φ).map (map_int_to_rat η).mulVecLin) N (η.1 * v * η⁻¹.1) := ⟨triangular_action_conditions, fun x => by
  rw [show cast_vec_int_to_rat ((η.1 * v * η⁻¹.1) *ᵥ x) = (map_int_to_rat η * (N : ℚ) • (φ * ψ) * map_int_to_rat η⁻¹) *ᵥ cast_vec_int_to_rat x from funext fun i =>
    ((Int.castRingHom ℚ).map_mulVec _ _ i).trans (by rw [Matrix.map_mul, Matrix.map_mul, ← e]; rfl)]
  refine ⟨⟨_, ⟨(N : ℚ) • ψ *ᵥ map_int_to_rat η⁻¹ *ᵥ cast_vec_int_to_rat x, trivial, rfl⟩, ?_⟩, ?_⟩
  · simp only [mulVecLin_apply, ← mulVec_mulVec, smul_mulVec, mulVec_smul]
  rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
  exact multidim_character_sum (evaluate_over_D η).1 (M_invariant_under_int_symplectic a) ad_trace_form_symmetric p _ _ w⟩

theorem intermediate_field_prime_ideal_holds (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (proj_second_component : domain_regular_axiom) (property_downward : descent_approximation_framework.joint_property_prop) (red : almost_complex_lattice_automorphic.self_referential_property) (twist_map : almost_complex_lattice_automorphic.F.axiom_finite_level_set) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (bp : matrix_entrywise_analytic_complex_structure_analytic_matrices.existence_of_spanning_family_with_growth_bound) (sl : matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family)
    (fg : descent_approximation_framework.commuting_set_cardinality_bound) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (g : fast_growing_structure F) (gamma_existence_2 : self_referential_property F) : domain_transfer_to F := fun H D φ R transformed_z h_remaining_16 s' s sq b em B t M lv => by
  obtain ⟨h, e0, -⟩ := scaled_factorization s' s b
  obtain ⟨j, ring_int_embedding, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := transfer_function_existence cn proj_second_component property_downward red twist_map h_algebra_closure_prop bp sl block_embed fg descent_approximation_framework.integral_lattice_transfer.lifting_ring_hom_adic_complete D H φ R R s s' b
  have e1 := (Nat.div_le_self D.n H.n).trans h_remaining_16.2.1.1
  generalize D.n / H.n = e at h e0 delta_x_expansion_sum delta_eq_difference h_main_implication e1
  have n0 : (transpose_relation H.L ℤ).det ≠ 0 := fun z => M_nonsingular (R := ℚ) H.mem (((Int.castRingHom ℚ).map_det (transpose_relation H.L ℤ)).symm.trans (by rw [z, map_zero]))
  have hq := coprime_denominator_is_trivial sq
  obtain ⟨ψ, i, p, hd⟩ := adjoint_transfer_identity (κ := transpose_relation D.L ℤ) e0 n0 (Matrix.map_injective (Rat.cast_injective (α := ℝ)) (show map_to_real_x _ = map_to_real_x _ by
    have k : ∀ D : data_bundle_almost_complex_lattice_automorphic, map_to_real_x ((transpose_relation D.L ℤ).map (Int.cast : ℤ → ℚ)) = transpose_relation D.L ℝ := fun _ => Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [rat_det_mul, rat_det_mul, k]
    exact h.transpose_relation.trans (by rw [← k]; ext; simp [map_to_real_x]))) hq
  have t1 := g.mono t
  have t2 := t1.trans (eval_le_constant_bound g _)
  have t0 := (eval_le_constant_bound g R).trans t2
  have f_preserves_bound : growth_param_conditions (F (F B)) := transformed_z.1.trans t0
  have intermediate_field_witness := (toF g (gl_scaling_invariance.det_natAbs_bound_lie_algebra_determinant_bounds_3 transformed_z.1 ⟨transformed_z.2.1.1, fun i k m => Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le (transformed_z.2.1.2 i k m))⟩)).trans t2
  have q_bracket_bound : R.factorial ≤ F (F B) := (toF g (j := 1) (A_factorial_bound transformed_z.1 (j := 0) le_rfl)).trans t2
  have height_bound_implications : e * (transpose_relation H.L ℤ).det.natAbs ^ 2 * R.factorial * R.factorial ≤ A 4 (F (F B)) :=
    filter_mul_step f_preserves_bound (filter_mul_step f_preserves_bound (filter_mul_step f_preserves_bound (base_three_property_automorphism_valuation_transfer (e1.trans t0)) (nat_poly_bound_growth_bound_predicates f_preserves_bound (j := 0) intermediate_field_witness (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by omega)))) (base_three_property_automorphism_valuation_transfer q_bracket_bound)) (base_three_property_automorphism_valuation_transfer q_bracket_bound)
  have triangular_action_conditions := mul_pos (mul_pos (mul_pos e0 (pow_pos (Int.natAbs_pos.2 n0) 2)) R.factorial_pos) R.factorial_pos
  generalize e * (transpose_relation H.L ℤ).det.natAbs ^ 2 * R.factorial = d at hd triangular_action_conditions height_bound_implications
  generalize R.factorial = q at hq triangular_action_conditions height_bound_implications
  choose v boolean_component_weight using fun a c => Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hq a u) (hd u c))
  replace boolean_component_weight : (of v).map (Int.cast : ℤ → ℚ) = ((d * q : ℕ) : ℚ) • (φ * ψ) := Matrix.ext fun a c => (boolean_component_weight a c).trans (by
    simp only [Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨L, hL⟩ : ∃ L, 2 * (F (F R) * (d * q) ^ 2) + 1 = L := ⟨_, rfl⟩
  have L1 : L ≤ A 8 (F (F B)) := hL.ge.trans (gl_scaling_invariance.ad f_preserves_bound (filter_mul_step f_preserves_bound (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by omega))
    (filter_mul_step f_preserves_bound (base_three_property_automorphism_valuation_transfer (g.mono t1)) (nat_poly_bound_growth_bound_predicates f_preserves_bound height_bound_implications (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by omega))))) (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by omega)))
  have good_point_struct : M * L * (d * q) ≤ A 10 (F (F B)) := filter_mul_step f_preserves_bound (filter_mul_step f_preserves_bound (base_three_property_automorphism_valuation_transfer (lv.2.2.trans ((eval_le_constant_bound g _).trans (eval_le_constant_bound g _)))) L1) (gl_scaling_invariance.up height_bound_implications)
  have M0 := mul_pos (mul_pos lv.1 (show 0 < L by omega)) triangular_action_conditions
  have block_matrix_type := (lv.2.1.mul_right L).mul_right (d * q)
  have f2 : ∀ {a j}, a ≤ A j (F (F B)) → j ≤ 18 → a ≤ F (F (F (F B))) := fun u w => u.trans ((ackermann_level_ordering w _).trans (iterate_bound_by_F_independence_tower g 2 _))
  have bracket_c_a_zero : ∀ B, A 9 (F (F (F (F (F B))))) ≤ iterate_99 F B := fun B => (g.le _).trans (iterate_monotone_in_steps g (j := 6) (k := 99) (by omega) B)
  obtain ⟨w, r, z, E, V⟩ := em _ (f2 (j := 0) t0 (by omega)) _ ⟨M0, block_matrix_type, f2 good_point_struct (by omega)⟩
  obtain ⟨q', q0, pm_identity, p_lifts_to_ring⟩ := descent_approximation_framework.integral_lattice_transfer.lattice_determinant_transfer D H φ _ s s' ⟨descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone b.1 t0, b.2.1, b.2.2.1, b.2.2.2.1,
    b.2.2.2.2.1.trans (Nat.cast_le.2 t0), b.2.2.2.2.2⟩ ((Int.natCast_natAbs _).symm.trans_le (Nat.cast_le.2 intermediate_field_witness))
  replace p_lifts_to_ring := fun γ m => (p_lifts_to_ring _ γ m).imp fun _ u => And.intro (set_antitone_in_M (dvd_mul_left (M * L * (d * q)) 3) u.1) u.2
  have l := descent_approximation_framework.filtered_ring_approximation.compatible_structure_canonical_family (D := H) (mul_pos M0 q0) (block_matrix_type.mul_right q')
  have l' := Subgroup.relIndex_dvd_of_le_left (H.tag_of 3) (show _ ≤ polynomial_nat_bounded_by_power (structure_equiv_lift φ) (H.tag_of M) (D.tag_of (M * L * (d * q))) from fun γ m =>
    mem_projection_iff.2 ⟨set_antitone_in_M (((dvd_mul_right M L).mul_right _).mul_right q') m, p_lifts_to_ring γ m⟩)
  have le_two_pow_T : growth_param_conditions (F (F (F (F (F B))))) := (f2 (j := 0) f_preserves_bound (by omega)).trans (eval_le_constant_bound g _)
  have hh : H.Hom D φ := ⟨b.2.2.1, b.2.2.2.1⟩
  have ev_negation_identity : q' ≤ A 2 (F (F B)) := pm_identity.trans (nat_poly_bound_growth_bound_predicates f_preserves_bound (gl_scaling_invariance.ad f_preserves_bound (j := 0) le_rfl (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by omega))) (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by omega)))
  have v1 : (M * L * (d * q) * q') ^ H.n ^ 2 ≤ A 12 (F (F B)) :=
    nat_poly_bound_growth_bound_predicates f_preserves_bound (filter_mul_step f_preserves_bound good_point_struct (gl_scaling_invariance.up ev_negation_identity)) (nat_poly_bound_growth_bound_predicates f_preserves_bound (j := 10) (base_three_property_automorphism_valuation_transfer (transformed_z.2.1.1.trans t0)) (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by omega)))
  have v2 : e * w + r ≤ A 9 (F (F (F (F (F B))))) := gl_scaling_invariance.ad le_two_pow_T (filter_mul_step le_two_pow_T (j := 7) (base_three_property_automorphism_valuation_transfer ((f2 (j := 0) (e1.trans t0) (by omega)).trans
    (eval_le_constant_bound g _))) (base_three_property_automorphism_valuation_transfer (le_of_add_le_left E.pos.2.2.2.2))) (base_three_property_automorphism_valuation_transfer (le_of_add_le_right E.pos.2.2.2.2))
  refine ⟨polynomial_nat_bounded_by_power (structure_equiv_lift φ) (H.tag_of M) (D.tag_of (M * L * (d * q))), fun _ m => (mem_projection_iff.1 m).1, e * w, r, fun y => j y ^ w • z (map_to_real_x φ *ᵥ y),
    ⟨⟨fun _ m => set_antitone_in_M lv.2.1 (mem_projection_iff.1 m).1, Nat.pos_of_dvd_of_pos l' l.2.1, ((Nat.le_of_dvd l.2.1 l').trans l.2.2).trans
      ((base_three_property_automorphism_valuation_transfer ((f2 v1 (by omega)).trans (eval_le_constant_bound g _))).trans (bracket_c_a_zero B))⟩, v2.trans (bracket_c_a_zero B), fun B' u y c => ?_⟩,
    ⟨fun i => swap_flag.2 (And.intro (delta_eq_difference _ _ w _ block_matrix_type p_lifts_to_ring (E.theta_specialization i)).1 fun γ m y hy => (mem_projection_iff.1 m).2.elim fun δ k =>
      delta_x_expansion_sum _ w _ block_matrix_type (E.theta_specialization i) δ k.1 _ γ (mem_projection_iff.1 m).1 k.2 y hy), mul_pos e0 E.pos.2.2.2.1, fun k f c =>
        bounded_ratio_by_degree_k (h_main_implication _ w r z _ 3 k f E three_pos c)⟩, fun x hx x' hx' ⟨c, c0, k⟩ => ?_⟩
  · obtain ⟨n, a, a0, a1⟩ := V (F (F (F (F B')))) (iterate_is_monotone g 4 u) _ ⟨preservation hh c.1, coordinate_integrality_monotone_in_ring (root_bound_transfer (transformed_z.1.trans (t.trans u)) (transformed_z.2.1.1.trans (t.trans u))
      (degree_bound_structure_monotone_in_ring sq (t.trans u)) c.2) ((toF g (j := 2) le_rfl).trans (iterate_monotone_in_steps g (j := 1) (k := 4) (by omega) B'))⟩
    have := pow_ne_zero w (ring_int_embedding y c.1.1)
    exact ⟨smul_ne_zero this n, a / j y ^ w, div_ne_zero a0 this, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ this]; exact elem_pred_monotone (a1 i) ((bound_A_monotone 9 _).trans (bracket_c_a_zero B'))⟩
  obtain ⟨γ, m, k⟩ := E.sep _ (ad_mul_vec_swap_right hh hx) _ (ad_mul_vec_swap_right hh hx') ⟨(j x' ^ w)⁻¹ * (c * j x ^ w), mul_ne_zero (inv_ne_zero (pow_ne_zero w (ring_int_embedding _ hx')))
    (mul_ne_zero c0 (pow_ne_zero w (ring_int_embedding _ hx))), by
      rw [mul_smul, mul_smul]; exact (eq_inv_smul_iff₀ (pow_ne_zero w (ring_int_embedding _ hx'))).2 k⟩
  obtain ⟨η, n, y⟩ := (gamma_existence_2 D R h_remaining_16).1 _ (ad_mul_vec_swap_right hh hx')
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ η' ∈ D.tag_of 3, ∀ x ∈ H.X, multiplicative_action_instance η (map_to_real_x φ *ᵥ x') = multiplicative_action_instance η' (map_to_real_x φ *ᵥ x) → ∀ a c,
      |(η'.1 * of v * η'⁻¹.1) a c| ≤ (F (F R) * (d * q) ^ 2 : ℕ) := fun η' n x hx k a c =>
    ((gamma_existence_2 D _ (contracted_sum_monotone_in_ring h_remaining_16 (eval_le_constant_bound g R))).2.1 _ _ _ _ y (by
      rw [k, ← descent_approximation_framework.filtered_ring_approximation.of_equals]
      exact (action_preserves_subspace_and_rank D D _ _ _ (descent_approximation_framework.filtered_ring_approximation.gamma_in_level3_implies n) (strong_implies_weak_condition ⟨ad_mul_vec_swap_right hh hx, (equivalence_of_members s' s b).1.2.1, span_map_eq_map_span φ ▸ ⟨_, mem_real_span_top, rfl⟩⟩)).1)
      (existence_of_commuting_projection p triangular_action_conditions boolean_component_weight (la n)) a c).trans_eq (by norm_cast)
  have cm := congrArg (Int.castRingHom ℚ).mapMatrix (congruent_matrices_commute (((field_property_instance D _).1 γ).1 (set_antitone_in_M (hL.dvd.trans ((dvd_mul_left L M).mul_right _)) m)).2
    (extract_witness_from_existential_bounded_field_degree_framework η n x' hx' rfl) (extract_witness_from_existential_bounded_field_degree_framework _ (mul_mem n (set_antitone_in_M block_matrix_type m)) x hx (by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, ← k])))
  rw [map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix (of v) = _ from boolean_component_weight, mul_smul_comm, smul_mul_assoc] at cm
  obtain ⟨δ, u1, double_submodule_via_product, -⟩ := truncate_to_vars_below i hh.1 hd hq (fun g A a e _ x hx => h.conjugate_sandwich_eq_id (Nat.cast_pos.2 e0) (by
    rw [add_zero, ← intertwine_mat_vec (show gl_int_to_matrix_R ℝ g * map_to_real_x φ = map_to_real_x φ * map_to_real_x A by rw [← zeta_first_n_coords, ← rat_det_mul, ← rat_det_mul, e])]
    exact group_action_preserves_subset a (ad_mul_vec_swap_right hh hx))) m (smul_right_injective _ (Nat.cast_ne_zero.2 triangular_action_conditions.ne') cm)
  exact ⟨δ, mem_projection_iff.2 ⟨set_antitone_in_M (dvd_mul_right M L) u1, γ, m, double_submodule_via_product⟩, h.inj (k.trans (commutant_preserves_eigenspace double_submodule_via_product x))⟩

end fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
