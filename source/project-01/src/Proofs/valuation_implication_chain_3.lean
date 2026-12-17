import Proofs.good_valuation_transfer
import Proofs.valuation_approx_galois
import Proofs.height_spectrum_bound
set_option autoImplicit false
namespace ideal_saturation_main_theorems.B
open MvPolynomial
theorem diophantine_height_bound_chain : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → height_bound_over_number_fields_ambient_hypotheses_valuation_transfer → ideal_generation_with_spectrum → bounded_degree_ideal_equigenericity.height_bound_theorem := by
  intro o holds_commutation_under_algebra_map gl_integral_lift N n d r
  obtain ⟨a, D, gl_integral_lift⟩ := gl_integral_lift N n d r
  obtain ⟨c, holds_commutation_under_algebra_map⟩ := holds_commutation_under_algebra_map N n D a r
  refine ⟨c + c * (3 * (c * (a + 1))), fun K _ _ e S I gt_implies_trivial_gt => ?_⟩
  obtain ⟨g, t, G, t0, l, s, gt, off⟩ := gl_integral_lift K e S I gt_implies_trivial_gt
  obtain ⟨L, R, _, _, _, _, _, x, u, χ, f, image_preserves_family, top, n0, z, dg, sz⟩ := holds_commutation_under_algebra_map K e _ G (Nat.mul_pos t0 (Finset.prod_pos fun w _ => height_spectrum_bounds.to_nat_primrec w)) gt off
  have d_dx2 : bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (saturation_2 (gen (span_2 (algebraMap K L) G))) x := ⟨image_preserves_family.1.2, image_preserves_family.2⟩
  rw [((o.gen N K _ G).2.2.2 L _).1, (o.field N K L _).2.1, s, (o.move N K I g).2.2.2.2.2.1] at d_dx2
  exact ⟨L, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, u, χ, f.trans (Nat.le_add_right _ _), polynomial_nor_bound.sigma_fst_is_type_fn o.move d_dx2, top, n0, z, dg.trans (Nat.le_add_right _ _),
    fun α => (height_spectrum_bounds.weight_function_sieve_bilinear_intersection_axioms o.height_bound_14 (sz α)).trans (height_spectrum_bounds.le_of_le_default S t0 Module.finrank_pos f l)⟩
end ideal_saturation_main_theorems.B
