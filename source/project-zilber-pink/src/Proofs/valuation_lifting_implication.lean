import Proofs.valuation_height_bound_2
import Proofs.bounded_field_degree_2
import Proofs.p_adic_frobenius_lift
import Proofs.adic_completeness
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
open Matrix filtration_structure_filtration_weight_decomposition MvPowerSeries
theorem composite_implication_valuation_matrix_and_height_bound (hP : level_three_pair_property) (hO : level_3_lifting_property) (hH : level_one_integral_property) : level_4_lifting_property_with_degree_bound := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨abs_le_one_cases, -, h3⟩ := hH s
  obtain ⟨main_result_step_three, c0, h4⟩ := adic_completeness_from_prime_bound s.hH.1
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + s.s.N * (s.s.N * (3 * c₀)), by omega, ?_⟩
  rintro p e rfl hc r Λ N b h h' G G' Γ ⟨G₀, G₀', γ, -, -, -, pr, ar, u, u'⟩
  have hp := e.v.hp.1
  have w := wt_mu_dot_product_bound e.toapprox_condition_A
  have W := r.nat_poly_bound_growth_bound_predicates.1.1
  obtain ⟨O, p_lifts_to_ring, max_bound_bounded_arithmetic_instances_3_2, sat⟩ := r.local_ring_lift_condition
  replace h1 := h1 Λ p e.μ hp (by omega) w
  have a := ((h1 _ _ N G₀ G₀' γ W pr).2.2 1 r.φ₁ G G' Γ r.nat_poly_bound_growth_bound_predicates.1 ar).1
  have a' : Pair p e.H e.μ Λ r.φ N (G.map r.ι) (G'.map r.ι) (Γ.map r.ι) := ⟨⟨map_preservation_p_adic_approximation_main_3 a.wn.1 _, map_preservation_p_adic_approximation_main_3 a.wn.2 _⟩, matrix_condition_map_ring_hom a.up _, phi_galois_ring_map_compat a.mapped_G_satisfies_condition _ r.nat_poly_bound_growth_bound_predicates.2.1⟩
  have un : ∀ G : sq_matrix _ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W), ¬ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ restricted_submatrix_determinant e.H e.μ G → IsUnit (restricted_submatrix_determinant e.H e.μ (G.map r.ι)) := fun G u =>
    maximal_ideal_jacobson_unit max_bound_bounded_arithmetic_instances_3_2 ((Ideal.span_singleton_le_iff_mem _).2 (twisted_discriminant O)) fun t => u (sat _ ((Ideal.mem_span_singleton.1 t).trans (r.ι.map_det _).symm.dvd))
  obtain ⟨Z, z, F⟩ := h2 Λ p e.μ hp (by omega) w r.O r.φ N _ _ _ O p_lifts_to_ring
    (fun a h => Ideal.mem_span_singleton.1 (max_bound_bounded_arithmetic_instances_3_2.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) a' (un G u) (un G' u')
  have up := (h1 _ _ N _ _ _ O a').1.up
  rw [matrix_construction_map_ring_hom r.nat_poly_bound_growth_bound_predicates.2.1] at F up
  obtain ⟨⟨k, q_bracket_bound⟩, pm_identity⟩ := approximation_by_tau r.ι (((h4 p e.μ hp (by omega) w).2 _ _ W.2 (Ideal.mem_span_singleton_self _)).map C) O.1
    (fun i e => z i (right_ne_zero_of_mul e)) F up
  obtain ⟨a, s, e1, e2, g_inverse_lipschitz⟩ := val r.ι sat O.1 (fun t => max_bound_bounded_arithmetic_instances_3_2.ne_top (Ideal.span_singleton_eq_top.2 t)) q_bracket_bound
  obtain ⟨j, hj⟩ := not_forall.1 fun t => e2 ((map_natCast C p).symm.dvd.trans (const_dvd_iff_coeff_dvd.2 t))
  refine ⟨j, ⟨Z, z, F, fun i => (h3 p e rfl (by omega) r).2 s j (Z i) hj (g_inverse_lipschitz _ (pm_identity i)) j le_rfl⟩, fun d1 d2 => ?_⟩
  have := det_norm_conj_diag_product (matrix_mv_polynomial_entries e.H e.μ e.W) (map_ring_hom_valuation_matrix_and_height_bound e.H e.μ (C : e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) (valuation_matrix_adjugate_entry (iterated_map_valuation_estimate (mvps_hom_factors_through_univariate r.nat_poly_bound_growth_bound_predicates.1.2.2.1 r.nat_poly_bound_growth_bound_predicates.1.2.2.2) hp.two_le (iterate_map_multiply r.φ₁ G) rfl (fun _ => rfl)
    (fun i j => is_poly_of_degree_le_iff_coeff_zero.2 (d1 i j)) (fun i j => is_poly_of_degree_le_iff_coeff_zero.2 (d2 i j)) N))
  refine (minpoly_degree_le_dim W.1 (Eq.mp (congrArg (cyclic_vector_property_cartan_subalgebra_spectral _) e1) this) hj).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc e.s.N]
  exact Nat.mul_le_mul_right _ le_add_self
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
