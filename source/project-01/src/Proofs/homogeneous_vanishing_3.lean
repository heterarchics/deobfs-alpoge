import Proofs.product_manifold_charts
import Proofs.homogeneous_bilinear_chart
import Proofs.inner_product_projection
set_option autoImplicit false

open MvPolynomial Filter Topology derivation_frame_existence
open Matrix hiding vec

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace trace_product_vanishing_contraction
variable {N : ℕ} {J : Type} {G : J → hermitian_complex_structure N} {x : E N}

theorem trace_integrality_bound_valuation_integrality_bounds_5 (x z : E N) : trace (proj_comp_distrib x * proj_comp_distrib z) = inner_product_def z x * inner_product_def x z / (inner_product_def x x * inner_product_def z z) := by
  show ∑ i, ∑ j, x i * star (x j) / inner_product_def x x * (z j * star (z i) / inner_product_def z z) =
    (∑ i, star (z i) * x i) * (∑ j, star (x j) * z j) / _
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_image (h : ∀ j, eval x (G j) = 0) {w : E N} (hw : polynomial_evaluation_pairing G x w = 0) {f : hermitian_complex_structure N} (hf : f ∈ gen G) :
    eval x f = 0 ∧ ∑ i, eval x (pderiv i f) * w i = 0 := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨j, rfl⟩ := m
    exact ⟨h j, congrFun hw j⟩
  | zero => simp
  | add f g _ _ a b =>
    refine ⟨by rw [map_add, a.1, b.1, add_zero], ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib, a.2, b.2, add_zero]
  | smul g f _ a =>
    refine ⟨by rw [smul_eq_mul, map_mul, a.1, mul_zero], ?_⟩
    simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum,
      a.2, mul_zero]

theorem euler_relation_homogeneous {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (h : ∀ j, eval x (G j) = 0) : polynomial_evaluation_pairing G x x = 0 := by
  refine _root_.funext fun j => ?_
  have := congrArg (eval x) (hG j).sum_X_mul_pderiv
  rw [map_nsmul, h j, smul_zero, map_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [map_mul, eval_X, mul_comm]

end trace_product_vanishing_contraction

theorem homogeneous_fiber_properties_hold : homogeneous_fiber_properties := fun N J G x => by
  refine ⟨⟨fun h => ⟨h.1, fun j => h.2 _ (Ideal.subset_span ⟨j, rfl⟩)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩,
    fun h w => ⟨fun hw => _root_.funext fun j => hw _ (Ideal.subset_span ⟨j, rfl⟩), fun hw f hf => (trace_product_vanishing_contraction.matrix_image h.2 hw hf).2⟩,
    fun a ha => ?_, fun h => ⟨inner_product_projection_analysis.projection_matrix_continuous_at h, torsion_bound_explicit.nonzero_self_pair_nonzero h, fun z hz => ⟨fun e => inner_product_projection_analysis.span_single hz e.symm, ?_⟩⟩,
    fun d hG h => ⟨trace_product_vanishing_contraction.euler_relation_homogeneous hG h.2, fun a ha => ⟨⟨smul_ne_zero ha h.1, fun j => ?_⟩, fun w => ?_⟩⟩⟩
  · exact (trace_product_vanishing_contraction.matrix_image (w := 0) h.2 (_root_.funext fun j => by simp [polynomial_evaluation_pairing]) hf).1
  · by_cases h : x = 0
    · rw [h, smul_zero]
    · exact inner_product_projection_analysis.projection_scalar_invariance h ha
  · have e : inner_product_def z x = star (inner_product_def x z) := by simp [inner_product_def, dotProduct, mul_comm]
    rw [trace_product_vanishing_contraction.trace_integrality_bound_valuation_integrality_bounds_5, e]
    simp [torsion_bound_explicit.nonzero_self_pair_nonzero h, torsion_bound_explicit.nonzero_self_pair_nonzero hz]
  · rw [torsion_bound_explicit.loc_scale (hG j), h.2 j, mul_zero]
  · rw [torsion_bound_explicit.homogeneous_bilinear_scalar_pullout hG, smul_eq_zero_iff_right (pow_ne_zero _ ha)]

end ideal_saturation_main_theorems.spectral_sl2_analytic
