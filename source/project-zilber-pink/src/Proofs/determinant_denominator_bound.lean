import Proofs.integrality_symplectic_height
import Proofs.diophantine_approx_bounds_2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : growth_param_conditions Z) {P : MvPolynomial σ ℂ}
theorem det_minor_abs_bound {D : data_bundle_almost_complex_lattice_automorphic} (s : bounded_integral_element_bounded_integrality D Z) : (transpose_relation D.L ℤ).det.natAbs ≤ A 1 Z := by
  have : bounded_by_s_class (iterated_ack_right_bound s.1) D.L 0 := ⟨s.2.1⟩
  have := ((holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (elem_pred_monotone (K.cons_bit (K := ℂ) (iterated_ack_right_bound s.1) 99 (b := (transpose_relation D.L ℂ).det) (by decide) ()) (iterated_ack_right_bound_bounded_by_A1 s.1 99))).2.2.2.2.2.2 (transpose_relation D.L ℤ).det
    ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast, Int.abs_eq_natAbs] at this
  exact Int.ofNat_le.1 this
theorem den_divisibility {q : ℚ} (h : vanishing_ideal_cone_geometry Z q) : q.den ∣ Z.factorial :=
  Nat.dvd_factorial q.den_pos ((holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (K.P.algebraic_element_preserved_forward (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl).1
theorem scaled_w_pair_in_relation (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) {D : data_bundle_almost_complex_lattice_automorphic} {α y} (s : bounded_integral_element_bounded_integrality D Z) (a : D.matroid_isomorphism D α) (q : neighborhood_structure Z α) (c : main_structure_valuation_subgroup_factorization D Z y) :
    main_structure_valuation_subgroup_factorization D (A 1 Z) (W.integrality_conditions_main α y) := by
  obtain ⟨-, -, e, b, -⟩ := action_preserves_subspace_and_rank D D _ _ y a (L.strong_implies_weak_condition (le_H_plus_one_times_pi D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩).2.2.2.2.1)
  exact ⟨((field_special_element_in_closure D).2.1 _ (a.2.2.2 y c.1.1)).2 ((congrArg (D.product_height · _) b).trans (e.trans (((field_special_element_in_closure D).2.1 y c.1.1).1 c.1))),
    trivial_iteration_bounds.map_submodule_by_linear s.1 s.2.1.1 (fun x => K.P.algebraic_element_preserved_forward (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
