module
public import Proofs.valuation_polynomial_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial
open scoped Polynomial.Bivariate

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}

theorem nonzero_implies_unit {a : R.base_valuation_subring} (ha : R.valuation_ring_hom_valuation_power_series_derivations a ≠ 0) : IsUnit a := by
  have hle : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L a) ≤ 1 := mem_ring_iff_val_le_one.1 a.2
  have hlt : ¬ R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L a) < 1 := by
    rw [← reduction_zero_iff_valuation_lt_one a.2, valuation_coe_subtype]
    exact ha
  have h1 : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L a) = 1 := le_antisymm hle (not_lt.1 hlt)
  have ha0 : (a : k) ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (a : k)⁻¹ ∈ R.base_valuation_subring := by
    rw [ValuationSubring.mem_comap, mem_ring_iff_val_le_one, map_inv₀, map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem coefficients_in_subring_lift_derivation_preserves_valuation_lt_one_group {P : F[X][Y]} (hP : ∀ j i, algebraMap F L ((P.coeff j).coeff i) ∈ R.W) :
    ∃ P' : R.base_valuation_subring[X][Y], P'.map (mapRingHom (algebraMap R.base_valuation_subring k)) = P.map (mapRingHom (algebraMap F k)) := by
  refine coefficients_lift_to_subring fun j i => ?_
  rw [coeff_map, coe_mapRingHom, coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact hP j i

omit [Algebra F L] [IsScalarTower F k L] in
theorem lift_coefficient_compatibility {P : F[X][Y]} {P' : R.base_valuation_subring[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.base_valuation_subring k)) = P.map (mapRingHom (algebraMap F k))) (j i : ℕ) :
    ((P'.map (mapRingHom R.valuation_ring_hom_valuation_power_series_derivations)).coeff j).coeff i = R.reduce_base_element (algebraMap F k ((P.coeff j).coeff i)) := by
  have e := congrArg (fun Q : k[X][Y] => (Q.coeff j).coeff i) h
  simp only [coeff_map, coe_mapRingHom] at e
  rw [coeff_map, coe_mapRingHom, coeff_map, ← e]
  exact (valuation_coe_subtype _).symm

theorem aeval_aeval_map_commutes {P : F[X][Y]} {P' : R.base_valuation_subring[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.base_valuation_subring k)) = P.map (mapRingHom (algebraMap F k))) (x y : K) :
    algebraMap K L (aevalAeval x y P) = aevalAeval (algebraMap K L x) (algebraMap K L y) P' := by
  rw [aeval_aeval_algebra_map_commute, ← aeval_aeval_map_ring_hom_compat (B := k), ← h, aeval_aeval_map_ring_hom_compat]

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
