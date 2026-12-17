module
public import Proofs.hahn_series_valuation
public import Proofs.local_uniformization_uniqueness
public import Proofs.modular_uniformization
public import Proofs.complex_embedding_cardinality
public import Proofs.laurent_hahn_series_map
public import Proofs.modular_discriminant_analytic
public import Proofs.power_series_algebra
public import Proofs.taylor_series_algebra_2
public import Proofs.torsion_weierstrass_lattice
public import Proofs.weierstrass_p_continuity
public import Proofs.eisenstein_formula_instance
public import Proofs.weierstrass_point_add
public import Proofs.period_pair_lattice_shifts
public import Proofs.torsion_height_bounds_2
public import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4

private theorem goal_from_seven_hypotheses (hE : embeddable_into_complex_numbers)
    (hT : main_implication_chain_valuation_height_bounds_5_10) (hC : analytic_torsion_x_coordinate)
    (hS : analytic_family_convergence) (hM : modular_parameterization_existence) (hF : local_j_invariant_expansion)
    (hB : analytic_factorization_property_valuation_height_bounds_5) :
    main_hahn_series_condition :=
  hT hE (namespace_valuation_height_bounds_5_2 hC hS hM hF hB local_uniformization_uniqueness_implies_main analytic_to_power_series_lift_valuation_height_bounds_5_3)

private theorem goal_from_three_hypotheses (hS : analytic_family_convergence)
    (hG : weierstrass_parametrization_surjective) (hL : product_formula_modular) : main_hahn_series_condition :=
  goal_from_seven_hypotheses embeddable_into_complex_numbers_main
    main_implication_chain_holds_valuation_height_bounds_5_4 main_result_valuation_height_bounds_5_5 hS
    (weierstrass_p_hypothesis_chain_instance hG eisenstein_g2_g3_formula_instance hL weierstrass_p_continuity_holds)
    main_modular_theorem_local_j_expansion implies_analytic_factorization_property

theorem hahn_series_condition_holds_unconditionally : main_hahn_series_condition :=
  goal_from_three_hypotheses analytic_family_convergence_main_result
    (uniformization_from_finiteness_valuation_height_bounds_5_2 weierstrass_p_main_result)
    (main_conjunction_prop_result (lattice_discriminant_from_finiteness_unconditional weierstrass_p_main_result)
      eisenstein_g2_g3_formula_instance)

end valuation_height_bounds_4
