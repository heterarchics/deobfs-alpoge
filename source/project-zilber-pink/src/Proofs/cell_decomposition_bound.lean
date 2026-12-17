import Proofs.bounded_approximation
import Proofs.implicit_function_local_solution
import Proofs.monotone_in_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_approximation_properties_2
open almost_complex_lattice_automorphic gl_scaling_invariance K Matrix
variable {D : data_bundle_almost_complex_lattice_automorphic} {R b : ℕ}

theorem c_n_le_D_n (c : group_action_analytic_solution.chart_data_structure D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem y0_norm_bound_bounded_approximation_properties_2 (s : bounded_integral_element_bounded_integrality D R) : ‖unit_conjugate D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  obtain ⟨P, a, b, c, d⟩ := s.2.2 (i, ())
  exact (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality R _ ⟨P, a, b, c, (Polynomial.aeval_algebraMap_apply ℂ (D.y₀ i) P).trans ((congrArg _ d).trans (map_zero _))⟩).1

set_option synthInstance.maxSize 9999 in
theorem height_inv_inv_le (s : bounded_integral_element_bounded_integrality D R) (c : group_action_analytic_solution.chart_data_structure D) (h : coordinate_integrality ℂ R c.B) :
    ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * c.B = 1 ∧ ∀ i j, ‖G i j‖ ≤ A 35 R + 1 := by
  obtain ⟨F, solve_linear_system, -⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  have : sc_reaches_class (sc_from_ack_two s.1) D.n 0 := ⟨s.2.1.1⟩
  have : sc_reaches_class (sc_from_ack_two s.1) c.N 0 := ⟨(c_n_le_D_n c).trans s.2.1.1⟩
  have : algebraic_element ℂ (sc_from_ack_two s.1) c.B 0 := ⟨h⟩
  obtain ⟨G, h_main_conjunction, G2⟩ := (diophantine_approximation_and_covering.cardinality_bound_complex (tower_one_lower_bound (j := 30) s.1) (S := fun G : Matrix (Fin c.N) (Fin D.n) ℂ => G * c.B = 1) (count_in_set (sc_from_ack_two s.1) _ 30)
    (bounded_equivalence_monotone (sc_from_ack_two s.1) 30) (x := LinearMap.toMatrix' F) (ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, solve_linear_system, one_mulVec])).1
  rw [A_composition_law_bounded_growth_height_transcendence] at G2
  exact ⟨G, h_main_conjunction, fun i j => (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (G2 (i, j, ()))).1⟩

theorem from_bound (s : bounded_integral_element_bounded_integrality D R) (c : group_action_analytic_solution.chart_data_structure D) (h : coordinate_integrality ℂ R c.B) (l : A 50 R ≤ b) : phi_T_existence D b c := by
  have f_preserves_bound := s.1
  have n := s.2.1.1
  obtain ⟨G, h_main_conjunction, G2⟩ := height_inv_inv_le s c h
  have : R ≤ R := le_rfl
  have : A 35 R ≤ A 35 R := le_rfl
  exact local_solution_with_derivative c R.cast_nonneg (by positivity) (fun i j k => by exact_mod_cast s.2.1.2 i j k) (y0_norm_bound_bounded_approximation_properties_2 s) h_main_conjunction G2 rfl (by
    exact_mod_cast le_trans (show 200 * (D.n * (D.n * R * (D.n * (R + 1))) + D.n * (A 35 R + 1) + (R + 1)) ^ 4 ≤ A 50 R from by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound) l)

variable {F : ℕ → ℕ} (g : fast_growing_structure F)
include g
theorem field_implies_property (h : diophantine_approximation_and_covering.prop_holds_diophantine_approximation_and_covering_5 F) : matrix_bound_condition F := fun D R b s l =>
  have := (J.infl_le_one_step g R).trans l
  matrix_entry_bound_bounded_approximation_properties_2_3 (le_trans (by decide) (s.1.trans this)) (s.2.1.1.trans this) fun y m => ((h D R b s l).1 y m).imp_right (·.1)
theorem of_bounded_approximation_properties_2 : phi_T_universal_condition (iterate_99 F) := fun _ R _ s l c h => from_bound s c h.1 ((diophantine_approximation_and_covering.A_9i_le_iterated_F g R (i := 0) (k := 9)).trans (diophantine_approximation_and_covering.iterate_bound_by_threshold g l))
end fast_growing_bounds_algebraic.bounded_approximation_properties_2
