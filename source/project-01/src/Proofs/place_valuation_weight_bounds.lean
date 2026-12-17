import Mathlib
import Proofs.place_valuation_weight
import Proofs.finite_place_valuation_4
import Proofs.finite_place_pairing_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open NumberField

theorem P.polynomial_q_identity : valuation_compatible_data.poly_q := fun _ _ _ w _ hp hwp =>
  ⟨fun _ h1 hn => P.valuation_of_coprime_eq_one w hp hwp h1 hn,
    fun _ _ total_coeff_degree hwu => P.algebraic_integer_valuation_power_bound w hp hwp total_coeff_degree hwu⟩

theorem P.galois_height_sum_bound_main : valuation_compatible_data.lie_adjoint_and_bilinear_forms := fun _ _ _ w _ hp hwp _ _ a b hcard => by
  obtain ⟨c, -, -, hc⟩ := lie_adjoint_and_bilinear_forms w hp hwp Finset.univ (by simpa using hcard) a b
  exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩

theorem P.place_distance_properties_consequence : valuation_compatible_data.matrix_bound_from_data := fun _ _ _ w a b c =>
  ⟨by rw [P.cross_ratio_explicit_formula, max_comm 1 (w a), max_comm 1 (w b)], P.pair_ratio_valuation_le_one w _ _, P.pair_ratio_valuation_symmetric w _ _,
    P.pair_ratio_valuation_ultrametric w _ _ _ (P.pair_s_one_ne_zero b), fun ha => P.cross_ratio_lt_one_iff_valuation_diff_lt_one w ha⟩

theorem P.place_weight_properties_consequence : valuation_compatible_data.place_weight_properties := fun _ _ _ _ _ _ _ _ D Λ a b c => by
  convert place_weight_properties D Λ a b c using 0

theorem P.place_weight_symmetry_holds : valuation_compatible_data.place_weight_symmetry := fun _ _ _ _ _ _ _ _ Λ => place_weight_symmetry Λ

theorem P.place_cokernel_vanishes_consequence : valuation_compatible_data.local_parametrization_near_cusp := fun _ _ _ _ _ _ S τ x => local_parametrization_near_cusp S τ x

end height_comparison_framework
