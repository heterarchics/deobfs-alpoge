module
public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
variable {G : ℕ → ℕ}

namespace entropy_admissibility
variable (h : entropy_admissibility G)
include h

theorem height_closed_under_ring_ops : size_bound_class.inverse_and_integer_relation_preservation G := h.1

theorem bounded_degree_polynomial_representation_height_integrality_etale_results : size_bound_class.number_field_p_adic_transfer G := h.2.1

theorem dependent : size_bound_class.non_indep_bounded_is_small G := h.2.2.1

theorem expand_by_count : size_bound_class.derivation_preserves_bound G := h.2.2.2.2.2.2.2.1

theorem norm : size_bound_class.polynomial_restriction_existence G := h.2.2.2.2.2.2.2.2.1

theorem etale_composition_result : size_bound_class.coordinate_complexity_bound G := h.2.2.2.2.2.2.2.2.2.1

theorem to_function_integral : size_bound_class.Integral G := h.2.2.2.2.2.2.2.2.2.2.1

end entropy_admissibility

namespace inverse_and_integer_relation_preservation
variable (h : size_bound_class.inverse_and_integer_relation_preservation G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ} {a : E.K}
include h

theorem mem_inv_x (ha : bounded_dependence_with_constant g E.y a) : bounded_dependence_with_constant (G g) E.y a⁻¹ :=
  (h E g a a ha ha).2.2.2.1

theorem valuation_int_cast (ha : bounded_dependence_with_constant g E.y a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    bounded_dependence_with_constant (G g) E.y (m : E.K) :=
  (h E g a a ha ha).2.2.2.2.2 m hm

end inverse_and_integer_relation_preservation

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
