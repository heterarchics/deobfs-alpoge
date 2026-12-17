import Proofs.nilpotent_operator_derivative
import Proofs.nilpotent_norm_bounds
import Proofs.local_invertibility_ball

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem filtration_matroid (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) : uniform_growth_bound := fun D a => by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, mu_prime_at_base, hE⟩ := norm_bound_for_cubic_nilpotent (D := D)
  obtain ⟨B, e_base_sequence, hB⟩ := uniform_bound_for_parametric_family a
  have tuple_x : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (tuple_x _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  refine ⟨B * (1 + D.n * C * (E * C)), fun y hy γ hγ ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have one_le_y_x : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  rw [mul_assoc]
  refine hB _ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right K0) one_le_y_x) t (fun j => ⟨t0 j, ?_⟩) x hx _ ht
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', submonoid_element_is_nonsingular, ra', e, hg⟩ := exists_inverse_pair_acting_on_y0 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [parabolic_automorphism_structure.ad_linear_expansion ra'.1.2 e']
    exact existence_of_gamma_and_u_for_zeta3 e (by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map, ← map_pow, pow_three', (a.mapped_G_satisfies_condition j j j).2, map_zero])
  have norm_bound_4 : ad D.L ℂ (unit_conjugate (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [ad_complex_lifts_real]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (seminorm_growth_bound tuple_x norm_bound_4 z (p_adic_norm_bound a t0 (a.annihilator_is_zero.2 hx) submonoid_element_is_nonsingular ra' e' (by rw [hg]; exact ht) j)) mu_prime_at_base.le)
  obtain ⟨i, hi⟩ := integer_scaling_in_lattice γ⁻¹ (a.ind.ne_zero j)
  have r := fun i j => (h2 _ (positive_component_mul (inverse_gamma_preserves_property hγ) submonoid_element_is_nonsingular) i j).1
  have e1 : (gl_int_to_matrix_R ℝ γ⁻¹ * g) *ᵥ D.y₀ = y := by
    rw [← mulVec_mulVec, hg, multiplicative_action_instance, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).2, one_mulVec]
  rw [e1] at r
  have k := matrix_vector_entry_bound r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have matrix_left_inverse := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖y‖) / t j by ring, one_le_div₀ z] at matrix_left_inverse
  linarith

end almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
