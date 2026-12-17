import Proofs.eval_kernel_factorization
import Proofs.algebraic_independence_kernel
import Proofs.transcendence_weight_valuation
import Proofs.gaussian_theta_ideals

namespace bounded_height_framework_2.gaussian_theta_transformations

open matrix_quadratic_forms_2 Module NumberField

theorem main_conjecture_statement_holds_gaussian_theta_transformations : main_conjecture_statement_matrix_quadratic_forms_4 := by
  intro g M hM hd
  have hL : def_factorial_power_bound g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M :=
    (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := existence_of_delta_for_divisible_M hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨main_result_matrix_quadratic_forms_4 hM.ne' hd,
    fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact algebraic_in_range_of_algebra_map hM h hρ (main_result_matrix_quadratic_forms_4 hM.ne' hd τ h L i y hy hζ).1
    (constant_maclaurin_implies_algebraic hM (even_iff_two_dvd.2 (.trans (by decide) h₄))
      (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

theorem genus_is_positive (g : ℕ) : 0 < conductivity_threshold g := by
  unfold conductivity_threshold def_factorial_power_bound bounding_constant_definition
  positivity

theorem primitive_root_ideal_base_change {g M : ℕ} (hM : 0 < M) (hd : conductivity_threshold g ∣ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L) (hy : proportional_to_embedding i (theta_series_zero_linear_term M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) : ideal_base_change_property L i τ M :=
  ((main_conjecture_statement_holds_gaussian_theta_transformations g M hM hd).1 τ hτ L i y hy hζ).1

theorem auxiliary_growth_implies_range_membership {g M : ℕ} (hM : 0 < M) (hd : conductivity_threshold g ∣ M) :
    range_membership_from_ae_constancy g M hM :=
  (main_conjecture_statement_holds_gaussian_theta_transformations g M hM hd).2

def uniform_log_discriminant_bound : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ,
    ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      finrank ℚ L = d → proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          m.adjusted_height ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

theorem hypothesis_implies_uniform_bound (h : epsilon_height_bound_conjecture) :
    uniform_log_discriminant_bound := by
  intro g ε hε
  obtain ⟨M₀, h_continuous_bound, hM⟩ := h g ε hε
  refine ⟨M₀ * conductivity_threshold g, Nat.mul_pos h_continuous_bound (genus_is_positive g), fun M hM' hd d => ?_⟩
  obtain ⟨C, hC⟩ := hM M hM' ((dvd_mul_right _ _).trans hd) d
  exact ⟨C, fun τ hτ L _ _ i y total_coeff_degree hy hζ F _ _ ρ hρ m hm =>
    hC τ hτ L i y total_coeff_degree hy hζ
      (primitive_root_ideal_base_change hM' ((dvd_mul_left _ _).trans hd) hτ L i y hy hζ)
      F ρ hρ m hm⟩


theorem ideal_containment_for_large_multiples_gaussian_theta_transformations_2 : ideal_containment_for_large_multiples_gaussian_theta_transformations_3 :=
  fun g => ⟨conductivity_threshold g, genus_is_positive g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (primitive_root_ideal_base_change hM hd hτ L i y hy hζ).ge⟩

end bounded_height_framework_2.gaussian_theta_transformations

