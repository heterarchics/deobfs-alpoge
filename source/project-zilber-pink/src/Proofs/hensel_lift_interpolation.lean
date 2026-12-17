module
public import Proofs.hasse_derivative_companion
public import Proofs.galois_height_averaging

@[expose] public section

noncomputable section
namespace bounded_height_framework.One
open Polynomial NumberField bounded_height_framework.height_bound_implications.algebraic_height_bounds_3

def sc_bound_coefficient {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((monic_poly_from_coeffs_hensel_lift_main_2 (charpoly_coeff_vector d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (monic_poly_from_coeffs_hensel_lift_main_2 (charpoly_coeff_vector d x₀))))

def is_gamma_transform_of {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ reversed_hasse_list γ, PowerSeries.coeff 0 f = 0 → f = 0

def partial_derivative_log_ratio {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def power_series_factorization_existence : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  is_gamma_transform_of (charpoly_coeff_vector d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    monic_poly_from_coeffs_hensel_lift_main_2 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (sc_bound_coefficient x₀ u)

def schanuel_absolute_value_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → is_gamma_transform_of (charpoly_coeff_vector d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (partial_derivative_log_ratio (charpoly_coeff_vector d x₀) u f : F) ≤ 1) →
    w (sc_bound_coefficient x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (sc_bound_coefficient x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (charpoly_coeff_vector d x₀) f ≠ 0 →
        padicNorm q (partial_derivative_log_ratio (charpoly_coeff_vector d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (charpoly_coeff_vector d x₀) f)) < 1) →
        w x₀ = 1 → w (sc_bound_coefficient x₀ u) < 1

def auxiliary_embedding_existence : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, is_gamma_transform_of (charpoly_coeff_vector d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (sc_bound_coefficient x₀ (v b))).det ≠ 0

def padic_valuation_row_ops : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, padic_valuation_condition q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧ padic_valuation_condition q x ((C' * V) a₀) ∧
      ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def height_lower_bound_hensel_lift_main_2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, is_gamma_transform_of (charpoly_coeff_vector d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.eval (charpoly_coeff_vector d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : ℚ) ^ e * MvPolynomial.eval (charpoly_coeff_vector d x₀) f ∧
      ∀ b, V b l / x l = partial_derivative_log_ratio (charpoly_coeff_vector d x₀) (v b) f) →
  green_function_bound x V (s * (diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d) - degree_factorial_bound d)

def main_implication_chain_2_field_jacobian_criterion_main : Prop := hasse_naturality_bound → power_series_root_factorization → power_series_factorization_existence
def polynomial_evaluation_bounds : Prop := hasse_naturality_bound → power_series_factorization_existence → root_valuation_bound_hensel_lift_main_2 → nonarchimedean_bound_via_monic_polys → schanuel_absolute_value_bound
def main_implication_chain_4_field_jacobian_criterion_main : Prop := power_series_factorization_existence → auxiliary_embedding_existence
def main_implication_chain_b_hensel_lift_main_2 : Prop := schanuel_absolute_value_bound → auxiliary_embedding_existence → padic_valuation_row_ops → height_lower_bound_hensel_lift_main_2
def aeval_scalar_compat : Prop := hasse_naturality_bound → height_lower_bound_hensel_lift_main_2 → schanuel_height_assembly

theorem intermediate_hypotheses_c_implies_main_theorem (h₀ : hensel_lift_power_series_hensel_lift_main_2) (h₁ : hasse_naturality_bound) (h₂ : unit_poly_coeff_bounds) (h₃ : companion_charpoly_factorization) (h₄ : monic_poly_splitting)
    (h₅ : main_implication_chain_two_hensel_lift_main_2_2) (h₆ : main_implication_chain_2_field_jacobian_criterion_main) (h₇ : polynomial_evaluation_bounds) (h₈ : main_implication_chain_4_field_jacobian_criterion_main) (h₉ : padic_valuation_row_ops)
    (h₁₀ : main_implication_chain_b_hensel_lift_main_2) (h₁₁ : aeval_scalar_compat) : schanuel_height_assembly :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have curve_decomposition_on_zero_set := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ curve_decomposition_on_zero_set roots.1 roots.2) (h₈ curve_decomposition_on_zero_set) h₉)

end bounded_height_framework.One
