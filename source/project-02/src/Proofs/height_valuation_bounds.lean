import Proofs.valuation_ring_conjunction_bundle
import Proofs.galois_norm_two_point
import Proofs.combinatorial_ackermann_bound
import Proofs.diophantine_approx_instance

namespace bounded_height_framework.height_bound_conjectures_2
open integral_covering_and_lifting.coefficient_bundle (canonical_chain)

theorem Field.conjunction_2 : Field.extended_scheme_height_properties :=
  Field.two_point_galois_norm_condition (Field.seq_elem.top canonical_chain adelic_structure.main_result_140).1 (diophantine_approximation_main.seq_elem.smooth_discriminant canonical_chain)
    (diophantine_approximation_main.seq_elem.number_field_subalgebra_property_holds canonical_chain (diophantine_approximation_main.seq_elem.smooth_discriminant canonical_chain))

theorem bound_with_factorial (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    main_height_bound_statement_height_bound_conjectures_3 g s (1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 22 s + 4 * s + 2 * s * ((4 * g + 2) ^ 4).factorial) :=
  (Field.seq_elem.top canonical_chain adelic_structure.main_result_140).2 Field.conjunction_2 g s _ _ pos (by positivity)
    (div_le_one_of_le₀ (by linarith [s.cast_nonneg (α := ℝ)]) (by positivity)) (combinatorial_bound_g_le_s s g pos le)

end bounded_height_framework.height_bound_conjectures_2
