import Proofs.polynomial_growth_bound_6
import Proofs.congruence_subgroup_invariance

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.trivial_iteration_bounds
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial
open matrix_determinant_diophantine_approximation.J (meet_infimum_predicate_transfer compatible_structure_canonical_family)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (mul_e2_eq_self : divisibility_base_property) (it : good_tuple_structure_polynomial_representation_and_determinant_solvers.zilber_pink_proof) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra)
open galois_descent_framework.galois_congruence_uniqueness (set_antitone_in_M agrees_with_f_on_D_M invariant_under_delta_shift)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
open tower_exp_and_integral_bounds K.P

omit [Fintype κ] in
theorem pair_matrix_linear_map_mul {x : κ → ℂ} {c : ℂ} (h : contraction_like_map Z x) (n : c ≠ 0) : contraction_like_map Z fun i => c * x i :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => (mul_eq_zero.1 (congrFun e i)).resolve_left n), s * c⁻¹, mul_ne_zero a (inv_ne_zero n), fun i => by
    rw [mul_assoc, inv_mul_cancel_left₀ n]; exact b i⟩
theorem map_submodule_by_linear {G : Matrix (Fin r) (Fin r) ℝ} {y : Fin r → ℝ} (z : growth_param_conditions Z) (l : r ≤ Z) (a : coordinate_integrality ℝ Z G) (b : coordinate_integrality ℝ Z y) :
    coordinate_integrality ℝ (A 1 Z) (G *ᵥ y) :=
  have : sc_reaches_class (iterated_ack_right_bound z) r 0 := ⟨l⟩
  have : algebraic_element ℝ (iterated_ack_right_bound z) G 0 := ⟨a⟩
  have : algebraic_element ℝ (iterated_ack_right_bound z) y 0 := ⟨b⟩
  coordinate_integrality_monotone_in_ring (K.cons_bit (iterated_ack_right_bound z) 99) (iterated_ack_right_bound_bounded_by_A1 z 99)
variable (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure)
include lv le_H_plus_one_times_pi action_preserves_subspace_and_rank field_special_element_in_closure
theorem algebraic_preserved_under_action {γ : gl_int D.n} {y} (z : growth_param_conditions Z) (n : D.n ≤ Z) (h : γ ∈ D.tag_of M) (s : ∀ i j, |γ.1 i j| ≤ Z) (c : main_structure_valuation_subgroup_factorization D Z y) :
    main_structure_valuation_subgroup_factorization D (A 1 Z) (multiplicative_action_instance γ y) := by
  obtain ⟨-, -, a, b, -⟩ := action_preserves_subspace_and_rank D D _ _ y ((lv D 3).2 γ (membership_implies_condition h))
    (L.strong_implies_weak_condition (le_H_plus_one_times_pi D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩).2.2.2.2.1)
  rw [show map_to_real_x (int_vec_to_rat γ) = L.gl_int_to_matrix_R ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨((field_special_element_in_closure D).2.1 _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv h c.1.1)).2 ((congrArg (D.product_height · _) b).trans (a.trans (((field_special_element_in_closure D).2.1 y c.1.1).1 c.1))),
    map_submodule_by_linear z n (fun x => alpha_k_is_integer (s x.1 x.2.1) (le_trans (by decide) z)) c.2⟩
include mul_e2_eq_self it ho
theorem rational_conjugation_uniqueness (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (g : fast_growing_structure F) : galois_height_theory F := fun D R q B b M w r η m l u v γ h => by
  have z : growth_param_conditions B := le_trans q.sd.1 b
  have a1 := eval_le_constant_bound g B
  have a2 := eval_le_constant_bound g (F B)
  have a3 := eval_le_constant_bound g (F (F B))
  have a_le_t_minus_invR_times_J_with_Q := eval_le_constant_bound g (F (F (F B)))
  have h_instance_2 : ∀ i, D.symplectic_change_of_basis M w (η · i) := fun i => by
    have := (u.2.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
    rwa [mul_one] at this
  have iterate_B_le_ack_iterate_3 : D.tag_of M ≤ D.tag_of 3 := set_antitone_in_M m.2.1
  obtain ⟨δ, t1, t2, sum_bounded_by_next_growth⟩ : ∃ δ ∈ D.tag_of 3, γ * δ⁻¹ ∈ D.tag_of M ∧ ∀ i j, |δ.1 i j| ≤ F B :=
    let ⟨t, a, _, c⟩ := (q.gen B b M m).2 γ⁻¹ (set_antitone_in_M (one_dvd 3) (inv_mem h))
    ⟨t⁻¹, inv_mul_cancel_right t⁻¹ γ ▸ mul_mem (iterate_B_le_ack_iterate_3 c) h, inv_mem_iff.1 (by rwa [_root_.mul_inv_rev, inv_inv]), fun i j => (a i j).2⟩
  have eval_shifted : ∀ β y, (fun i => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β w (η · i) y) = fun i => (D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D β) y ^ w)⁻¹ * η (multiplicative_action_instance β y) i := fun β y =>
    funext fun i => div_eq_inv_mul _ _
  have : sc_reaches_class (iterated_ack_right_bound z) w 0 := ⟨le_trans (by omega) l⟩
  have z' : 65536 ≤ B := z
  obtain ⟨τ, P, -, hP⟩ := approximation_extension_with_vanishing lv mul_e2_eq_self it ho (Z := F (F (F (F B)))) (j := 1) (f := fun y i => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ w (η · i) y) m.1
    (le_trans z (by omega)) (by rw [Fintype.card_fin]; omega) u.2 
    (fun i => by rw [mul_one]; exact ((property_B_monotone_in_R D).2.2 _ _ _ (membership_implies_condition h)).2.1 _ (h_instance_2 i))
    ⟨by simpa using u.2.1, fun j φ a => by
      rw [mul_one] at a
      obtain ⟨P, p1, p2⟩ := (u.2.2 j φ).1 ⟨a.1, fun β e => a.2 β (iterate_B_le_ack_iterate_3 e)⟩
      refine (hb p1).imp fun C c y e => le_of_eq_of_le (congrArg _ ?_) (c _)
      simp only [eval_shifted]
      rw [hom p1, ← p2 _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv h e), ← agrees_with_f_on_D_M cn a h e, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, inv_pow, ← pow_mul, div_eq_inv_mul]⟩
    (fun k e _ => bounded_vanishing_extends lv g q b m (e.trans (tree_edge g (ackermann_bound_index_leq_A1 z _)))) fun y c => ⟨c.1.1, (v _ (by omega) y c).mono a_le_t_minus_invR_times_J_with_Q, by
      rw [← funext fun i => invariant_under_delta_shift cn (h_instance_2 i) t1 t2 c.1.1, eval_shifted]
      exact pair_matrix_linear_map_mul (v _ (by omega) _ ((algebraic_preserved_under_action lv le_H_plus_one_times_pi action_preserves_subspace_and_rank field_special_element_in_closure (le_trans z (by omega)) (q.sd.2.1.1.trans (by omega)) t1
        (fun i j => (sum_bounded_by_next_growth i j).trans (Nat.cast_le.2 a2)) c).mono (tree_edge g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (membership_implies_condition t1) c.1.1).1))⟩
  obtain ⟨N, n1, shift_two⟩ : ∃ N : Matrix (Fin r) (Fin r) ℂ, (∀ i a, vanishing_ideal_cone_geometry (A 4 (F (F (F (F B))))) (N i a)) ∧
      ∀ y ∈ D.X, ∀ i, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ w (η · i) y = ((τ • N) *ᵥ η y) i :=
    ⟨fun i a => (P i).coeff (.single a 1), fun i a => (hP i).2.1 _, fun y e i => ((hP i).2.2 y e).trans (by
      rw [height_inv_real_le_two (hP i).1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)⟩
  have nat_poly_bound_growth_bound_predicates : ∀ n, ∀ y ∈ D.X, ∀ i, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (γ ^ n) w (η · i) y = ((τ • N) ^ n *ᵥ η y) i := fun n => by
    induction n with
    | zero => exact fun y e i => by rw [pow_zero, pow_zero, one_mulVec]; exact agrees_with_f_on_D_M cn (h_instance_2 i) (one_mem _) e
    | succ n ih =>
      intro y e i
      rw [pow_succ, ← galois_descent_framework.K.lifted_composition cn _ h e, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, ih _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv h e), pow_succ, ← mulVec_mulVec, ← funext (shift_two y e)]
      simp only [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  obtain ⟨n, n0, coordinate_cell, nm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (compatible_structure_canonical_family lv m.1).2.1.ne' h
  have dt := congrArg det (show (τ • N) ^ n = 1 from Matrix.ext fun i a => sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 u.1 (((τ • N) ^ n - 1) i) (funext fun y => (Finset.sum_apply _ _ _).trans
      ((congrFun (sub_mulVec _ _ (η y)) i).trans (sub_eq_zero.2 ((nat_poly_bound_growth_bound_predicates n y y.2 i).symm.trans
        ((agrees_with_f_on_D_M cn (h_instance_2 i) nm.1.1 y.2).trans (congrFun (one_mulVec _) i).symm))))) a))
  rw [det_pow, det_smul, det_one, Fintype.card_fin] at dt
  replace coordinate_cell := coordinate_cell.trans ((compatible_structure_canonical_family lv m.1).2.2.trans (fintype_index g (contracted_sum_monotone_in_ring q.sd b) m))
  have ackermann_bound_by_A := irreducible_triple_structure.bound_A_monotone 4 (F (F (F (F B))))
  have e : A 5 (A 4 (F (F (F (F B))))) ≤ F^[9] B := (tower_additivity _ _ _).trans_le ((g.le _).trans (iterate_monotone_in_steps g (j := 5) (k := 9) (by omega) B))
  generalize A 4 _ = Y at n1 ackermann_bound_by_A e
  have y : growth_param_conditions Y := le_trans z (by omega)
  refine ⟨τ • N, fun i a => ?_, shift_two⟩
  have : sc_reaches_class (iterated_ack_right_bound y) r 0 := ⟨show r ≤ Y by omega⟩
  have : sc_reaches_class (iterated_ack_right_bound y) n 0 := ⟨show n ≤ Y by omega⟩
  have : algebraic_element ℂ (iterated_ack_right_bound y) N 0 := ⟨fun x => n1 x.1 x.2.1⟩
  have proj_omega_action : hermitian_complex_structure ℂ ((iterated_ack_right_bound y).tower_10_pow_100 99) fun p : Unit × ℂ => (p.2 ^ r * N.det) ^ n - 1 := filter_add_step _ 99
  have : algebraic_element ℂ (sc_from_ack_two y) τ 2 := ⟨coordinate_integrality_monotone_in_ring (holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit ℂ _ ((iterated_ack_right_bound y).f_preserves_bound 99) (Nat.zero_le _) (count_in_set _ _ 99) () τ (·.elim)
    (bounded_polynomial_root_bound proj_omega_action (sub_eq_zero.2 dt) ⟨0, by simp [i.pos.ne', n0.ne']⟩)) ((ackermann_monotone_in_level 1 (iterated_ack_right_bound_bounded_by_A1 y 99)).trans_eq (tower_additivity 1 1 Y))⟩
  have : algebraic_element ℂ (sc_from_ack_two y) (N i a) 0 := ⟨fun _ => n1 i a⟩
  have := K.cons_bit (K := ℂ) (sc_from_ack_two y) 5 (b := τ * N i a)
  exact elem_pred_monotone (this ()) e

end fast_growing_bounds_algebraic.irreducible_triple_structure.trivial_iteration_bounds
