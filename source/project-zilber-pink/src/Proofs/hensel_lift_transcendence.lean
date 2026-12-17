import Proofs.algebraic_lift_morphism
import Proofs.bounded_field_degree_2
import Proofs.hensel_lift_consistency
import Proofs.standard_structure_prop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition K A
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d M M' M'' : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q : triplet_structure e} {α : sq_matrix D.n ℚ} {η : sq_matrix D.n (contraction_like_map p)}
  {a : refined_local_solution_data e.w C e.s M} {b : refined_local_solution_data e.w C e.s M'} {c c' : refined_local_solution_data e.w C e.s 3} {h h' : sq_matrix e.s.N ℂ} {φ : b.R →+* a.R} {Γ : sq_matrix e.s.N a.R}
theorem hensel_lift_consequence_under_seven_hypotheses (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (fb : teichmuller_lift_step2) (property_N : algebraic_group_decomposition.integral_lattice_basis_property) (leaf_2 : loc_global_hypotheses) (red : equivalence_relation_and_approximation) : tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 12)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e _ => comprehensive_algebraic_structure e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := tale_main_theorem ty nat gl_int_to_matrix_R _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨abs_le_one_cases, h3⟩ := main_prop_holds_for_std_structure property_N g.hH.1
  obtain ⟨main_result_step_three, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := leaf_2.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A), fun M a m x => (h2 ⊤ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A) _ _ _ (integral_at_top m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨abs_le_one_cases, h3, factorial_is_unit_in_ring hasDerivAt_product_scaled (by omega) w.2.1⟩, leaf_2,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (E : comprehensive_algebraic_structure e)
include E
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
