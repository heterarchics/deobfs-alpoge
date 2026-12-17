import Proofs.derivation_height_bundle
import Proofs.log_height_sum_bound_3

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds

open NumberField Height Module diophantine_approximation_height_bounds

variable {ι F : Type} [Field F] [NumberField F]

theorem log_height_ratio_bound_parametrized_height_bounds_2 [Finite ι] (y : ι → F) (a b : ι) : logHeight₁ (y a / y b) ≤ logHeight y := by
  rw [logHeight₁_div_eq_logHeight]
  have h := logHeight_comp_le ![a, b] y
  have e : y ∘ ![a, b] = ![y a, y b] := by
    funext i
    fin_cases i <;> simp
  rwa [e] at h

theorem log_height_sum_bound_auxiliary_vanishing_and_main_results [Fintype ι] (t : ι → F) : logHeight t ≤ ∑ a, logHeight₁ (t a) := by
  have h := bounded_height_framework.V.bounded_height_number_field_structure.log_height_le_sum_log_height_one_height_bounds_valuations (t ∘ (Fintype.equivFin ι).symm)
  rw [logHeight_comp_equiv] at h
  exact h.trans_eq (Equiv.sum_comp (Fintype.equivFin ι).symm fun a => logHeight₁ (t a))

theorem logHeight1_eq_finrank_mul_ht (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hd.ne').symm

end bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds
