import Proofs.galois_span_factorization
import Proofs.analytic_growth_bounds_3
import Proofs.equivariant_homomorphism

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.weight_diagonal_matrix
open Matrix Filter Topology Metric almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)

theorem height_positive_multivariate_polynomial_analytic_bounds {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 M y} (b : D.Base M θ 𝒯) (h : y ∈ D.X) :
    0 < product_norm_ratio_sum D θ 𝒯 y := by
  obtain ⟨T, m, n⟩ := b.model.Z_F_family y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 (b.model.ne y h))⟩
theorem cons_vector_def (dep : iterative_auxiliary_existence) (norm_determinant_invariance_under_action : local_analytic_chart_bound) : equivalence_invariance_statement := fun D κ _ θ 𝒯 k b f c v₁ h i m => by
  obtain ⟨ε, e, ε0, norm_determinant_invariance_under_action⟩ := norm_determinant_invariance_under_action D κ θ 𝒯 k b f c v₁ h
  obtain ⟨n, symplectic_block_from_XZ⟩ := analytic_composition_bound_result i c.N
  obtain ⟨q, a, q0, a0, dep⟩ := dep D κ θ 𝒯 b (e * (n * m))
  refine ⟨q, n * m, a⁻¹ * (2 * 3 / ε) ^ (n * m), q0, fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have submonoid_element_is_nonsingular : uniformly_expressible_family D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.equiv_implies_bijective_and_image_containment d.1).1.1),
    L.hom_equivariance_of_ad d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := norm_determinant_invariance_under_action _ _ (ultraproduct_germs_and_hyperfilter.positive_component_mul submonoid_element_is_nonsingular ht) rfl
  have E := height_positive_multivariate_polynomial_analytic_bounds b (submonoid_element_is_nonsingular.2 _ y)
  simp only [← mulVec_mulVec] at p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable
  refine ⟨α, i₀, d, p2, fun s A v w x hA boolean_component_weight e0 x1 hj => ?_⟩
  subst e0
  refine ⟨_, one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith)), (symplectic_block_from_XZ s A w v _ 3 x hA boolean_component_weight (by positivity) p1 (by norm_num)
    x1).2 _ two_pow_le_ack_three (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => (pow_four_le_two_pow u z).trans' (norm_le_pi_norm _ (I j))) ad_H_is_diagonalizable
      fun j => hj (I j), (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, map_submodule_by_linear]
  congr 2
  field_simp

end almost_complex_lattice_automorphic.Z.weight_diagonal_matrix
