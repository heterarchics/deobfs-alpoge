import Proofs.hasse_derivative_lift

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open Polynomial NumberField

def ratio_mod_p {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((monic_poly_from_coeffs_hensel_lift_main_2 (number_field_height_closure.charpoly_coefficient_map d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (monic_poly_from_coeffs_hensel_lift_main_2 (number_field_height_closure.charpoly_coefficient_map d x₀))))

def power_series_interpolation_condition {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ reversed_hasse_list γ, PowerSeries.coeff 0 f = 0 → f = 0

def mv_polynomial_log_derivative {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def power_series_factorization_property : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  power_series_interpolation_condition (number_field_height_closure.charpoly_coefficient_map d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    monic_poly_from_coeffs_hensel_lift_main_2 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (ratio_mod_p x₀ u)

def norm_and_recursive_inequality_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ)
    (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      power_series_interpolation_condition (number_field_height_closure.charpoly_coefficient_map d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) u f : F) ≤ 1) →
    w (ratio_mod_p x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (ratio_mod_p x₀ u) ≤
      min (w x₀) (w (1 - x₀)) ∧ ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
        (∀ f ∈ 𝒮, MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f ≠ 0 → padicNorm q (mv_polynomial_log_derivative
            (number_field_height_closure.charpoly_coefficient_map d x₀) u f - ρ * padicValRat q (MvPolynomial.eval
                (number_field_height_closure.charpoly_coefficient_map d x₀) f)) < 1) →
        w x₀ = 1 → w (ratio_mod_p x₀ u) < 1

def determinant_nonsingularity_property : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d →
      LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, power_series_interpolation_condition (number_field_height_closure.charpoly_coefficient_map d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (ratio_mod_p x₀ (v b))).det ≠ 0

def padic_valuation_row_ops : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, padic_valuation_condition q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧
      padic_valuation_condition q x ((C' * V) a₀) ∧ ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def height_lower_bound_property_hensel_lift_transcendence : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, power_series_interpolation_condition (number_field_height_closure.charpoly_coefficient_map d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f ∧ ∀ b, V b l / x l =
      mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) (v b) f) →
  auxiliary_bound_property_hensel_lift_transcendence x V (s * (diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| /
      d) - degree_factorial_bound d)

def vandermonde_dual_numbers : Prop := divisibility_height_bounds_2 → power_series_polynomial_root_factorization → power_series_factorization_property
def polynomial_evaluation_bounds : Prop := divisibility_height_bounds_2 → power_series_factorization_property → root_valuation_bound_hensel_lift_transcendence → nonarchimedean_root_valuation_bound →
    norm_and_recursive_inequality_bounds
def linear_independence_embeddings : Prop := power_series_factorization_property → determinant_nonsingularity_property
def main_implication_chain_b_hensel_lift_main_2 : Prop := norm_and_recursive_inequality_bounds → determinant_nonsingularity_property → padic_valuation_row_ops → height_lower_bound_property_hensel_lift_transcendence
def aeval_scalar_compat : Prop := divisibility_height_bounds_2 → height_lower_bound_property_hensel_lift_transcendence → schanuel_height_assembly

theorem opaque_main_result_2 (h₀ : hensel_lift_power_series_hensel_lift_transcendence) (h₁ : divisibility_height_bounds_2) (h₂ : unit_poly_coeff_bounds) (h₃ : characteristic_polynomial_factorization)
    (h₄ : monic_poly_splitting)
    (h₅ : main_theorem_conjunction_hensel_lift_transcendence) (h₆ : vandermonde_dual_numbers) (h₇ : polynomial_evaluation_bounds) (h₈ : linear_independence_embeddings)
    (h₉ : padic_valuation_row_ops)
    (h₁₀ : main_implication_chain_b_hensel_lift_main_2) (h₁₁ : aeval_scalar_compat) : schanuel_height_assembly :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have curve_decomposition_on_zero_set := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ curve_decomposition_on_zero_set roots.1 roots.2) (h₈ curve_decomposition_on_zero_set) h₉)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
