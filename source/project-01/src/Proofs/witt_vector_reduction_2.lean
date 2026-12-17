import Proofs.monomial_elimination_data
import Proofs.witt_vector_filtration_22

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Matrix

theorem main_result_under_hypotheses_witt_vector_valuation_filtration_3 (hD : integrality_statement) (hF : matrix_place_valuation_bounds)
    (hE : integral_element_submodule_escape) (hI : infinite_place_norm_bounds) (hM : reduced_basis_monotonicity_statement)
    (hA : place_height_bounds) (hP : matrix_valuation_unit_ball) : matrix_reduction_implication := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : admissibility_condition_witt_vector_valuation_filtration_3 V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end bounded_height_framework_2.witt_vector_valuation_filtration
