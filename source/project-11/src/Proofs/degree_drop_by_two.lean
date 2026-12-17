import Proofs.minimal_polynomial_separability

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

theorem degree_drop_by_two {D : valuation_finsupp_type k F} (hD : 2 * (genus k F : ℤ) + 1 ≤ D.degree) (P Q : place_type_measure_minkowski_constructions k F) :
    (bounded_dimension (D - embed_pair_at_index P - embed_pair_at_index Q) : ℤ) = bounded_dimension D - 2 := by
  obtain ⟨ω, W, hW⟩ := exists_weight_and_module_satisfying_condition (k := k) (F := F)
  have hC := hW.implies_valuation_derivation_degree
  have w_integral_x := hC.field_extension_degree.1
  have key : ∀ E : valuation_finsupp_type k F, 2 * (genus k F : ℤ) - 2 < E.degree →
      (bounded_dimension E : ℤ) + genus k F = E.degree + 1 := fun E hE => by
    have h := hC E
    have : bounded_dimension (W - E) = 0 := by
      rw [bounded_dimension, negative_degree_divisor_is_bot (by rw [map_sub]; omega), finrank_bot]
    rw [this] at h
    simpa using h
  have hP : (embed_pair_at_index P : valuation_finsupp_type k F).degree = 1 := Finsupp.degree_single P 1
  have hQ : (embed_pair_at_index Q : valuation_finsupp_type k F).degree = 1 := Finsupp.degree_single Q 1
  have a := key D (by omega)
  have b := key (D - embed_pair_at_index P - embed_pair_at_index Q) (by rw [map_sub, map_sub]; omega)
  rw [map_sub, map_sub] at b
  omega

end multivariate_polynomial_homogeneous.valuation_trace_derivations
