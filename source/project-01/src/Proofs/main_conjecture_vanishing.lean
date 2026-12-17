import Proofs.eval_kernel_factorization
import Proofs.algebraic_independence_kernel

namespace matrix_quadratic_forms_2

theorem main_conjecture_statement_holds_matrix_quadratic_forms_2 : main_conjecture_statement_matrix_quadratic_forms_4 := by
  intro g M hM hd
  have hL : def_factorial_power_bound g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M := (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := existence_of_delta_for_divisible_M hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨main_result_matrix_quadratic_forms_4 hM.ne' hd, fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact algebraic_in_range_of_algebra_map hM h hρ (main_result_matrix_quadratic_forms_4 hM.ne' hd τ h L i y hy hζ).1 (constant_maclaurin_implies_algebraic hM
    (even_iff_two_dvd.2 (.trans (by decide) h₄)) (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

end matrix_quadratic_forms_2
