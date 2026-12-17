module
public import Proofs.galois_torsion_height

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4

theorem composition_theorem_height_bound (degree_bound_eq_2 : valuation_divisibility_by_p) (delta_bound_hypothesis : height_bound_by_log_p)
    (primrec_comp : discriminant_divisibility_by_three) : height_bound_and_divisibility :=
  fun F _ _ W p hΔ hp hp_lower_bound hN =>
    ⟨delta_bound_hypothesis F (j_invariant_variant W) p hp (degree_bound_eq_2 F W p hΔ hp hp_lower_bound hN), primrec_comp F W p hΔ hp hp_lower_bound hN⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
