import Proofs.poly_derivative_roots

section

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial bounded_height_framework.One bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

section Defs
variable {L : Type} [Field L] [CharZero L]

def factor_roots_valuation_condition (w : AbsoluteValue L ℝ) (N : ℝ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ hasse_derivative_list n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (power_series_log_derivative_at_zero s - ρ * e) < 1

def root_valuation_property_field_jacobian_criterion_main (w : AbsoluteValue L ℝ) (q : ℕ) (N : ℝ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → good_polynomial_condition_nonarchimedean_height_main w n g →
      factor_roots_valuation_condition w N ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧
      w (power_series_log_derivative_at_zero x - ρ * e) < 1
end Defs

def nonarchimedean_integer_valuation : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ), q.Prime →
    IsNonarchimedean w →
  w (q : L) < 1 → ¬ q ∣ m → w (m : L) = 1

def root_valuation_from_polynomial : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ) (N : ℝ)
    (c : ℕ → L) (e : ℕ → ℚ)
  (y : L), q.Prime → m < q → IsNonarchimedean w → 1 < N → y ≠ 0 → c m ≠ 0 →
  ∑ k ∈ Finset.range (m + 1), c k * y ^ k = 0 →
  (∀ k ≤ m, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = N ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = N ^ (-(f : ℝ))

def linear_combination_valuation_bound_field_jacobian_criterion_main : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q m : ℕ)
    (N : ℝ) (ρ j : L)
  (z eval2_hom_from_subring : ℕ → L) (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) < 1 → 1 < N →
      w ρ ≤ 1 →
  ¬ q ∣ f.den → ∑ i ∈ Finset.range (m + 1), z i = 0 → ∑ i ∈ Finset.range (m + 1),
      (i : L) * z i ≠ 0 →
  (∀ k ≤ m, w (z k) ≤ w (∑ i ∈ Finset.range (m + 1), (i : L) * z i)) →
  (∀ k ≤ m, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (eval2_hom_from_subring k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (m + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (m + 1), z i * eval2_hom_from_subring i = 0 →
  w (j - ρ * (f : L)) < 1

def inductive_step_nonarchimedean_bound : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ)
  (N : ℝ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) < 1 → 1 < N → w ρ ≤ 1 →
    root_valuation_property_field_jacobian_criterion_main w q N ρ n → root_valuation_property_field_jacobian_criterion_main w q N ρ (n + 1)

def nonarchimedean_valuation_bounds_2 : Prop := nonarchimedean_integer_valuation → unit_poly_coeff_bounds → power_series_order → hasse_deriv_taylor_vanishing → comp_linear_taylor →
    hensel_lemma_power_series_factorization →
  root_valuation_from_polynomial → linear_combination_valuation_bound_field_jacobian_criterion_main → inductive_step_nonarchimedean_bound

end bounded_height_framework.field_jacobian_criterion_main
