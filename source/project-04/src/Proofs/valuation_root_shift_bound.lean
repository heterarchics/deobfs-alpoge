module
public import Proofs.torsion_bound_weierstrass
public import Proofs.truncated_poly_valuation
public import Proofs.valuation_coeff_bound

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open Polynomial
open scoped NNReal

theorem valuation_bound_root_of_shifted_poly {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (hQ : Q.Monic) (x₀ a x₁ : K) (w e M : ℕ) (hw : 0 < w)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) (ha : v (a - x₀) ≤ r) (hx : v (x₁ - x₀) ≤ r)
    (hint : ∀ i m, v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m) ≤ 1)
    (ideal_restriction_norm_bound : ∀ i m, (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m ≠ 0 → (Q.natDegree - i) * M ≤ w * m 0 + w * m 1)
    (log_height_division_bound : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (bivariate_polynomial_substitution (RingHom.id K) Q a).coeff i)
    (y : K) (hy : (truncated_polynomial_transform (bivariate_polynomial_substitution (RingHom.id K) Q a) x₁ e).IsRoot y) :
    v y ≤ r ^ ((M : ℝ) / w - e) := by
  have hS : (bivariate_polynomial_substitution (RingHom.id K) Q a).Monic := hQ.map _
  have total_coeff_degree : (bivariate_polynomial_substitution (RingHom.id K) Q a).natDegree = Q.natDegree := hQ.natDegree_map _
  refine main_valuation_root_bound v _ hS x₀ x₁ e ((M : ℝ) / w) r hr hr1 hx
    (fun i => total_coeff_degree ▸ log_height_division_bound i) (fun i m => ?_) y hy
  have h := valuation_coefficient_power_bound v (Q.coeff i) x₀ a w ((Q.natDegree - i) * M) hw r hr1
    (hint i) (ideal_restriction_norm_bound i) ha m
  have exp_nilpotent_intertiner : (((Q.natDegree - i) * M : ℕ) : ℝ) / w = ((Q.natDegree - i : ℕ) : ℝ) * ((M : ℝ) / w) := by
    push_cast; ring
  rw [total_coeff_degree, ← exp_nilpotent_intertiner]
  simpa only [bivariate_polynomial_substitution, coeff_map] using h

end valuation_height_bounds_4.entropy_structure
