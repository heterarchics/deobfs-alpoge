import Proofs.isogeny_homomorphism
import Proofs.growth_bound_predicates_2
import Proofs.diophantine_approx_transfer_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (height_growth_structure irreducibility_and_nonzero symplectic_structure over_morphism_component_properties integrality_conditions_main)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up image_density_property integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open Z.ultraproduct_germs_and_hyperfilter (congruence_element_maps_to_group)
variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : vec_2 D.n ℝ} {q : ℚ} {l : sq_matrix D.n ℚ} {γ : gl_int D.n} {γ' : gl_int H.n}
theorem opaque_composition_conclusion (cn : image_density_property) (k : domain_regular_axiom) (property_downward : joint_property_prop) : def_descent_approximation_framework_6 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z bounded_of_succ _ i height_of_nat_inv_le_two s t => ?_⟩
  have h := homomorphism_from_structured_data s t
  have q0 := Rat.num_pos.2 (scaling_factor_positive_cone_pullback_descent s t)
  have ad_orthogonality : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := existence_of_unit_function h cn k
  refine ⟨fun f => ⟨up k s i height_of_nat_inv_le_two, fun ⟨F, a, b⟩ => (h.jet_implies k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition H) u1 _, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X (pow_mem (S := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition H) double_submodule_via_product _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (inner_product_of_Z_up H y), ← h.bool_flag_fin4.inner_product_of_Z_up cn rfl ad_orthogonality m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (triple_product_of_t_minus_one_is_zero y m).2.1]
    rfl
  have a := congruence_element_maps_to_group (((field_property_instance D 3).1 γ).1 g).1
  have b := ring_aut_fixes_primitive_root s g e f m
  have c := (triple_product_of_t_minus_one_is_zero y m).2.2 _ (multiplicative_action_instance γ' y) (Z.ultraproduct_germs_and_hyperfilter.map_ofReal_preserves a.1) (lift_vector_action b.1 y ▸ Z.ultraproduct_germs_and_hyperfilter.map_ofReal_preserves_action a (h.mem y m))
  have d := weighted_trace (D := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 (h.mem _ zero_mem_V)) h.bool_flag_fin4 cn rfl ad_orthogonality (gamma_membership_preserved _ g)
    (teichmuller_downward property_downward s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (ring_aut_fixes_primitive_root s g e f m).2) b.1 bounded_of_succ m
  rw [eq_map_of_real, eq_map_of_real, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
