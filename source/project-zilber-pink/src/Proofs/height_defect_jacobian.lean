import Proofs.hasse_derivative_companion
import Proofs.tale_point_data

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField Module bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def charpoly_coeff_vector (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def defect_at_b (x₀ : F) : ℝ := ht x₀ - normalized_varying_places_height x₀ - normalized_log_discriminant_algebraic_number_theory_minkowski F

variable {k} {d : ℕ}

def sc_bound_coefficient (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((monic_poly_from_coeffs_hensel_lift_main_2 (charpoly_coeff_vector k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (monic_poly_from_coeffs_hensel_lift_main_2 (charpoly_coeff_vector k d x₀))))

def is_gamma_transform_of (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ reversed_hasse_list γ, PowerSeries.coeff 0 f = 0 → f = 0

def partial_derivative_log_ratio (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def liftability_condition {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k) (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 → MvPolynomial.aeval γ (ξ i) = 0

def place_compatibility (P : FinitePlace F) (w : FinitePlace k) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def schanuel_height_assembly : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ degree_factorial_bound d ∧
  (∀ i, V.algebraic_independence_bounding.main_estimates_and_descent (degree_factorial_bound d) (ξ i)) ∧ ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
    LinearIndependent k v.row → liftability_condition ξ (charpoly_coeff_vector k d x₀) v →
    green_function_bound (fun i : {i // MvPolynomial.aeval (charpoly_coeff_vector k d x₀) (ξ i) ≠ 0} => MvPolynomial.aeval (charpoly_coeff_vector k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (charpoly_coeff_vector k d x₀) (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * defect_at_b x₀ - degree_factorial_bound d)

def p_adic_valuation_rationality : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ hasse_derivative_list n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logarithmic_derivative_coeff s) ≤ 1) → q.Prime → d < q → IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ hasse_derivative_list n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w (logarithmic_derivative_coeff s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (logarithmic_derivative_coeff x - ρ * e) < 1

def power_series_factorization_existence : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L)) (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → is_gamma_transform_of (charpoly_coeff_vector k d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    monic_poly_from_coeffs_hensel_lift_main_2 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (sc_bound_coefficient x₀ u)

def schanuel_absolute_value_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  is_gamma_transform_of (charpoly_coeff_vector k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f)) ≤ 1) →
    w (sc_bound_coefficient x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (sc_bound_coefficient x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 → w (sc_bound_coefficient x₀ u) < 1

def auxiliary_embedding_existence : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row → (∀ b, ∃ γ, is_gamma_transform_of (charpoly_coeff_vector k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (sc_bound_coefficient x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (sc_bound_coefficient x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (sc_bound_coefficient x₀ (v b))).det

def place_extension_sum_identity : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ), (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W = finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def ramification_log_inequality : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), place_compatibility P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F

def sum_log_min_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def local_bound_with_weights : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (lift_scale_factor : FinitePlace F → ℝ), (∀ P ∉ s, lift_scale_factor P = 0) ∧
    ∑ P ∈ s, lift_scale_factor P ≤ finrank ℚ F * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), place_compatibility P w →
      (∀ t : k, ∃ γ, is_gamma_transform_of (charpoly_coeff_vector k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
        w (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) ≤ 1) →
      P (sc_bound_coefficient x₀ u) ≤ Real.exp (lift_scale_factor P) * min (P x₀) (P (1 - x₀))

def height_lower_bound_hensel_lift_main_2 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ, is_gamma_transform_of (charpoly_coeff_vector k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ∧
      ∀ b, V b l / x l = partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) (v b) f) →
  green_function_bound x V (s * defect_at_b x₀ - degree_factorial_bound d)

def main_implication_chain_1_field_jacobian_criterion_main : Prop := companion_charpoly_factorization → power_series_root_factorization → unit_poly_coeff_bounds → p_adic_valuation_rationality
def main_implication_chain_2_field_jacobian_criterion_main : Prop := hasse_naturality_bound → power_series_root_factorization → power_series_factorization_existence
def polynomial_evaluation_bounds : Prop := hasse_naturality_bound → power_series_factorization_existence → root_valuation_bound_hensel_lift_main_2 → nonarchimedean_bound_via_monic_polys → p_adic_valuation_rationality → schanuel_absolute_value_bound
def main_implication_chain_4_field_jacobian_criterion_main : Prop := power_series_factorization_existence → auxiliary_embedding_existence
def main_implication_chain_5_field_jacobian_criterion_main : Prop := schanuel_absolute_value_bound → ramification_log_inequality → local_bound_with_weights
def main_implication_chain_b_hensel_lift_main_2 : Prop := schanuel_absolute_value_bound → auxiliary_embedding_existence → place_extension_sum_identity → sum_log_min_bound → local_bound_with_weights → height_lower_bound_hensel_lift_main_2
def aeval_scalar_compat : Prop := hasse_naturality_bound → height_lower_bound_hensel_lift_main_2 → schanuel_height_assembly

end bounded_height_framework.field_jacobian_criterion_main
