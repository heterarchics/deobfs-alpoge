module
public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
variable {G : ℕ → ℕ}

namespace entropy_admissibility
variable (h : entropy_admissibility G)
include h

theorem height_closed_under_ring_ops : has_nat_size.inverse_and_integer_relation_preservation G := h.1

theorem analytic_clear_denominator : has_nat_size.number_field_p_adic_transfer G := h.2.1

theorem dependent : has_nat_size.germ_implicit_function G := h.2.2.1

theorem expand_by_count : has_nat_size.derivation_preserves_bound G := h.2.2.2.2.2.2.2.1

theorem norm : has_nat_size.polynomial_restriction_existence G := h.2.2.2.2.2.2.2.2.1

theorem etale_composition_result : has_nat_size.unramified_condition G := h.2.2.2.2.2.2.2.2.2.1

theorem to_function_integral : has_nat_size.Integral G := h.2.2.2.2.2.2.2.2.2.2.1

end entropy_admissibility

namespace inverse_and_integer_relation_preservation
variable (h : has_nat_size.inverse_and_integer_relation_preservation G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ} {a : E.K}
include h

theorem one_inv_x (ha : bounded_dependence_with_constant g E.y a) : bounded_dependence_with_constant (G g) E.y a⁻¹ :=
  (h E g a a ha ha).2.2.2.1

theorem map_intCast_2 (ha : bounded_dependence_with_constant g E.y a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    bounded_dependence_with_constant (G g) E.y (m : E.K) :=
  (h E g a a ha ha).2.2.2.2.2 m hm

end inverse_and_integer_relation_preservation

end bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
