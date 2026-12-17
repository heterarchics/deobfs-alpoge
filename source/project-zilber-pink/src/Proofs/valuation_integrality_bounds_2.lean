import Proofs.denominator_integrality_equiv
import Proofs.matrix_iteration_degree_bound
import Proofs.ackermann_valuation_transfer
import Proofs.diophantine_approx_bounds_2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.dependence_transfer
open almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open almost_complex_lattice_automorphic.W (denominators_bounded_by)

theorem den {R m n : ℕ} (b : fast_growing_bounds_algebraic.growth_param_conditions R) {s : Matrix (Fin m) (Fin n) ℚ} (h : (theta_function_properties_trace_identities_and_valuation_bounds s).p R) : denominators_bounded_by (A 2 R) s :=
  (W.main_hypotheses_bundle_automorphic_transfer_framework_2.den K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality (matrix_denominator_iff.1 h)).imp fun _ u => ⟨u.1, u.2.1.trans ((K.ackermann_bound_index_leq_A1 b _).trans (K.P.bound_A_monotone 1 _)), u.2.2⟩
theorem bounded_pairwise_distance {R : ℕ} (b : fast_growing_bounds_algebraic.growth_param_conditions R) {D : data_bundle_almost_complex_lattice_automorphic} (s : choice_admissibility D.L R) {y v : vec_2 D.n ℝ} (h : coordinate_integrality ℝ R y) (h' : coordinate_integrality ℝ R v) : evaluation_norm_bound D y v ≤ A 2 R := by
  have : K.bounded_by_s_class (K.iterated_ack_right_bound b) D.L 0 := ⟨s⟩
  have : K.algebraic_element ℝ (K.iterated_ack_right_bound b) y 0 := ⟨h⟩
  have : K.algebraic_element ℝ (K.iterated_ack_right_bound b) v 0 := ⟨h'⟩
  have a : vanishing_ideal_cone_geometry (A 1 R) (evaluation_norm_bound D y v) := tower_exp_and_integral_bounds.denominator_monotone (K.cons_bit (K := ℝ) (K.iterated_ack_right_bound b) 99 (b := evaluation_norm_bound D y v) (by decide) ()) (K.iterated_ack_right_bound_bounded_by_A1 b 99)
  have := (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (K.dependence_transfer.algebraic_element_preserved_forward Complex.ofRealHom a)).1
  rw [Complex.ofRealHom_eq_coe, Complex.norm_real] at this
  exact ((Real.le_norm_self _).trans this).trans (by exact_mod_cast lt_ack_right 6 (A 1 R))
variable [Sc]
theorem uniform_bound_exists_valuation_integrality_bounds_3 (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (lift_family_to y)) 4 theta_function_properties_trace_identities_and_valuation_bounds fun K : ℕ => ∀ i, evaluation_norm_bound D y (int_to_rat_coe (cast_vec_int_to_rat (Pi.single i 1))) ≤ K :=
  .search_step_with_A (j := 2) (let ⟨K, h⟩ := (Set.finite_range fun i => evaluation_norm_bound D y (int_to_rat_coe (cast_vec_int_to_rat (Pi.single i 1)))).bddAbove
    (exists_nat_ge K).imp fun _ k i => (h ⟨i, rfl⟩).trans k) fun R b s => ⟨_, le_refl (A 2 R), fun i => bounded_pairwise_distance b (property_iff.1 s.1).2.1 (sigma_invariant.1 s.2)
      fun j => (Rat.cast_intCast (α := ℝ) _).symm.subst (motive := vanishing_ideal_cone_geometry R) (tower_exp_and_integral_bounds.alpha_k_is_integer (c := Pi.single (M := fun _ => ℤ) i 1 j.1) (by
        have := K.P.iterate_R_ge_two b (k := 1)
        rw [Pi.single_apply]; split_ifs <;> simp [this]) (K.P.iterate_R_ge_two b))⟩

end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.dependence_transfer
