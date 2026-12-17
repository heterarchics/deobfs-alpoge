import Proofs.bounded_coeff_dependence
import Proofs.monomial_variable_decomposition

set_option autoImplicit false
namespace derivation_frame_existence.primcodable_structure
open MvPolynomial

theorem supplementary_result_instance : homogeneous_poly_realization := by
  intro n d N A _
  refine ⟨fun y => ⟨monomial_decomposition.hom _, fun h k _ φ x _ hx => _root_.funext fun i => monomial_decomposition.zero_2 φ x (h i) hx, fun B _ φ => ?_⟩, fun F G hF hG => ?_⟩
  · have e1 : degree_bounded_polynomial (φ ∘ y) = map φ (degree_bounded_polynomial y) := by
      simp only [degree_bounded_polynomial, map_sum, map_mul, map_prod, map_C, map_X, Function.comp_apply]
    have e2 : ∀ i j, derivative_coefficient_polynomial (φ ∘ y) i j = map φ (derivative_coefficient_polynomial y i j) := fun i j => by
      simp only [derivative_coefficient_polynomial, map_sum, map_mul, map_prod, map_C, monomial_decomposition.opt, Function.comp_apply]
    have phi_preserves_sum_condition : ∀ i, (X i ^ N = ∑ j, derivative_coefficient_polynomial (φ ∘ y) i j * pderiv j (degree_bounded_polynomial (φ ∘ y))) ↔
        map φ (X i ^ N) = map φ (∑ j, derivative_coefficient_polynomial y i j * pderiv j (degree_bounded_polynomial y)) := fun i => by
      simp only [e1, e2, map_sum, map_mul, map_pow, map_X, pderiv_map]
    exact ⟨e1, fun h i => (phi_preserves_sum_condition i).2 (congrArg _ (h i)), fun hφ h i => map_injective φ hφ ((phi_preserves_sum_condition i).1 (h i))⟩
  · obtain ⟨a, ha⟩ := monomial_decomposition.eval_2 hF
    choose b hb using fun i j => monomial_decomposition.height_aeval_T (hG i j)
    exact ⟨Sum.elim a fun q => b q.1.1 q.1.2 q.2, ha, _root_.funext fun i => _root_.funext fun j => hb i j⟩

end derivation_frame_existence.primcodable_structure
