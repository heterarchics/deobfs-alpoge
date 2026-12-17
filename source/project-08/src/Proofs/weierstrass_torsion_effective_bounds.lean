import Proofs.j_height_lattice_bound
import Proofs.weierstrass_galois_action
import Proofs.abc_inequality_log

namespace bounded_height_framework.prime_sum_bounded_measurable.weierstrass_torsion_effective_bounds

open diophantine_approximation_height_bounds valuation_height_bounds_4 valuation_height_bounds_4.diophantine_approximation_and_torsion valuation_height_bounds_4.main_result_and_hypothesis_chain

theorem weierstrass_parametrization_surjective_result_weierstrass_torsion_effective_bounds : weierstrass_parametrization_surjective := uniformization_from_finiteness_valuation_height_bounds_5_2 weierstrass_p_main_result

theorem p_torsion_product_number_field_result : p_torsion_product_number_field_valuation_height_bounds_5_3 :=
  have hn := lattice_discriminant_from_finiteness_unconditional weierstrass_p_main_result
  torsion_descent_via_structure weierstrass_point_map_commutes_valuation_height_bounds_5_3
    (algebraicity_implies_torsion_descent_result finite_galois_stable_set_is_algebraic_result) torsion_structure_theorem
    (main_theorem_implication_f_instance
      (main_theorem_implication_d existence_of_period_pair_valuation_height_bounds_5_3
        (main_theorem_implication_c_placeholder weierstrass_parametrization_surjective_result_weierstrass_torsion_effective_bounds hn lattice_quotient_by_torsion_point_unconditional)
        main_result_instance_valuation_height_bounds_5 lattice_norm_lower_bound_by_height_valuation_height_bounds_5_3)
      (trivial_main_theorem_implication existence_of_period_pair_valuation_height_bounds_5_3 weierstrass_parametrization_surjective_result_weierstrass_torsion_effective_bounds hn main_namespace_instance_3))

theorem weierstrass_height_bound_weierstrass_torsion_effective_bounds (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : p.Prime) (h3 : 3 ≤ p) (h : ¬ galois_equivariant_torsion_embedding W p) :
    j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + 80 := by
  simpa [constant_eighty] using height_bound_property_C_at_eighty F W p hΔ hp h3 h

def tower_double_exp_weierstrass_torsion_effective_bounds (d n : ℕ) : ℕ := 2 ^ 2 ^ (2500 * 2 ^ d * (n + 2))

theorem bounded_height_conjecture_tower_bound (d n : ℕ) : extended_graph_type d (1 / (n + 1)) (tower_double_exp_weierstrass_torsion_effective_bounds d n) := bounded_height_framework.opaque_divisibility_property_holds d n

theorem bounded_height_conjecture_ninety_nine_bound (d : ℕ) : extended_graph_type d (1 / 100) (tower_double_exp_weierstrass_torsion_effective_bounds d 99) := by
  have h := bounded_height_conjecture_tower_bound d 99
  norm_num at h ⊢
  exact h

def bound (d D : ℕ) : ℕ := explicit_bound_formula_valuation_height_bounds_5_2 (10 ^ 700) 120 d (tower_double_exp_weierstrass_torsion_effective_bounds d 99) D

theorem main_effective_bound_theorem (hS : auxiliary_convergence_statement) (hI : height_bound_statement_valuation_height_bounds_5) (hF : large_prime_surjectivity_implies_full)
    (hE : combined_conjecture_hypothesis) : effective_bound_property bound ∧ rational_effective_bound_property (bound 1 1) :=
  arithmetic_function_conclusion hS hI hF hE _ bounded_height_conjecture_ninety_nine_bound

end bounded_height_framework.prime_sum_bounded_measurable.weierstrass_torsion_effective_bounds
