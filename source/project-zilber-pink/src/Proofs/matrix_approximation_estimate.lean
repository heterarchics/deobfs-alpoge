import Proofs.denominator_integrality_equiv
import Proofs.growth_bounds_approximation
import Proofs.rational_matrix_bounds
import Proofs.conjugation_transfer
import Proofs.galois_approx_parameter
import Proofs.uniform_joint_bound
import Proofs.ackermann_growth_bounds
import Proofs.automorphic_approximation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.matrix_approximation_estimates
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.descent_approximation_framework.Std
open W (over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality)

theorem monotone_sub {m n : ℕ} {ι : Matrix (Fin m) (Fin n) ℚ} {a b : Matrix (Fin m) (Fin m) ℚ} {a' b' : Matrix (Fin n) (Fin n) ℚ} (h : a * ι = ι * a')
    (k : b * ι = ι * b') : (1 + a + (1 + b)) * ι = ι * (1 + a' + (1 + b')) := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h, k]
theorem base_case_zero_index {m : ℕ} (a b : Matrix (Fin m) (Fin m) ℚ) : (1 + a + (1 + b)).map (Rat.cast : ℚ → ℝ) = 1 + a.map Rat.cast + (1 + b.map Rat.cast) :=
  show (Rat.castHom ℝ).mapMatrix _ = _ by simp only [map_add, map_one]; rfl
theorem ratio_of_values_A1 {n R : ℕ} (l : n ≤ R) (r : 65536 ≤ R) : 8192 * (n + 1) ^ 2 ≤ R ^ 4 :=
  calc _ ≤ 8192 * (2 * R) ^ 2 := by gcongr; omega
    _ = 32768 * 1 * R ^ 2 := by ring
    _ ≤ R * R * R ^ 2 := by gcongr <;> omega
    _ = R ^ 4 := by ring
theorem approximation_main_estimate (proj_second_component : domain_regular_axiom) (sp : growth_bounds_and_global_properties.additive_combinatorics_sieve) (quarter_min : descent_approximation_framework.involution_and_irreducible_submodule) {η : ℝ} (eta_pos : 0 < η) {D₀ : data_bundle_almost_complex_lattice_automorphic} {y₀ t₀} (C : matrix_determinant_diophantine_approximation.involutive_structure D₀ y₀ t₀) {n R : ℕ} (b : fast_growing_bounds_algebraic.growth_param_conditions R)
    (s : ((polynomial_closure D₀ y₀ t₀).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (covering_condition_weight_decomposition_proximity η))).p R) (D : data_bundle_almost_complex_lattice_automorphic) (ι X t) (a : irreducibility_and_nonzero D) (l : D.n ≤ n) (u : theta_functoriality D₀ D ι X X) (v : W.root_system_parameters D ι t₀ t) :
    finset_inr_univ (A 1 (A 1 R)) η D (integrality_conditions_main ι y₀) fun i => over_morphism_component_properties (t i) := by
  obtain ⟨_, _, -, quarter_min⟩ := quarter_min D₀ y₀ t₀ C n
  obtain ⟨-, ⟨hy, -⟩, bound_iterated, k_leq_R_bound⟩ := quarter_min D ι X t a l u v
  have r : 65536 ≤ R := b
  have r1 : R ≤ A 1 R := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl
  have l' : D.n ≤ R := l.trans s.2.1
  have m := growth_bounds_and_global_properties.polynomial_aeval_transfer.from_y D₀ D ι X X _ (1 + t₀ 0 + (1 + t₀ 1)) (1 + t 0 + (1 + t 1)) u (monotone_sub (v 0).1 (v 1).1)
    (fun ω k => (monotone_sub ((v 0).2 ω k).symm ((v 1).2 ω k).symm).symm) (growth_bounds_and_global_properties.of_two_matrices t₀ b (property_iff.1 s.1.1.1).2.1.1 fun k i j =>
        ⟨(s.1.2.2 k i j).2, (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (s.1.2.2 k i j).1)⟩)
  rw [show over_morphism_component_properties (1 + t 0 + (1 + t 1)) = 1 + over_morphism_component_properties (t 0) + (1 + over_morphism_component_properties (t 1)) from base_case_zero_index _ _] at m
  exact sp D _ _ η _ _ (growth_bounds_and_global_properties.galois_approximation_bounds.implies_E proj_second_component _ _ (le_trans (ratio_of_values_A1 l' r) (show R ^ 4 ≤ A 1 R from gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) b le_rfl (le_trans (by norm_num) r))))
    (fun i => let k := involution_preservation (k_leq_R_bound i).1 (k_leq_R_bound i).2.1; ⟨k.1, k.2, (k_leq_R_bound i).2.2.1, hy⟩) bound_iterated m ((inv_mul_cancel₀ eta_pos.ne').ge.trans
      (mul_le_mul_of_nonneg_right (((le_abs_self _).trans s.2.2).trans (Nat.cast_le.2 r1)) eta_pos.le)) (growth_bounds_and_global_properties.X_le_A (by omega))
theorem construct_submodule_family (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (tr : lie_algebra_padic_definitions) (proj_second_component : domain_regular_axiom) (gp : gl_n_over_l) (ha : measure_existence) (conditional_select : packing_bound) : growth_bounds_and_global_properties.additive_combinatorics_sieve :=
  growth_bounds_and_global_properties.construct_submodule_family cn matrix_entry_bound_conjTranspose tr proj_second_component gp ha growth_bounds_and_global_properties.norm_bound_via_real_span growth_bounds_and_global_properties.is_evaluation_lift_propagation (matrix_determinant_diophantine_approximation.galois_approximation_bounds.equiv_extension_pointwise_iff proj_second_component gp conditional_select)

end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.matrix_approximation_estimates
