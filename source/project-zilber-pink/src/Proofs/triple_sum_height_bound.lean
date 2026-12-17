import Proofs.filtration_height_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system

private lemma bound_x_by_half_J {x t J L : ℝ} (left_kernel_of_one_minus_eps : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem height_bound_for_triple_sum_elimination : height_bound_property_filtration_height_bounds := by
  intro F _ _ ι s J z u τ U V left_kernel_of_one_minus_eps hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change log_house (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change log_house (U j) ≤ 1 / 4 * (2 * J)
      exact bound_x_by_half_J left_kernel_of_one_minus_eps hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change log_house (V j) ≤ 1 / 4 * (2 * J)
      exact bound_x_by_half_J left_kernel_of_one_minus_eps hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
