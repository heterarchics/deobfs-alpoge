import Proofs.shear_substitution_height

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

def height_sum_formula_height_bound_framework_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def infinite_place_poly_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ),
      (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ eval_two_var_poly G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤
          Real.log (w ((x : F) + j * y))

def shear_polynomial_properties : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (shear_map j G).IsHomogeneous q) ∧
  (∀ x y : R, eval_two_var_poly (shear_map j G) (x + j * y) y = eval_two_var_poly G x y) ∧
  eval_two_var_poly (shear_map j G) 0 1 = eval_two_var_poly G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (shear_map j G) = shear_map (f j) (map f G)) ∧
  shear_map (-j) (shear_map j G) = G

def substitution_preserves_squarefree : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (shear_map j G)

def dehomogenized_coefficient_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, log_house (G.coeff i) ≤ B) →
    ∀ i, log_house ((shear_map (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def dehomogenize_mvpoly_fundamental : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R),
    G.IsHomogeneous q →
  (∀ i, (bivariate_to_univariate G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), bivariate_to_univariate (map f G) = (bivariate_to_univariate G).map f

def dehomogenized_squarefree_separable : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ)
    (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → eval_two_var_poly G 0 1 ≠ 0 →
    (bivariate_to_univariate G).natDegree = q ∧ (bivariate_to_univariate G).Separable

def bezout_identity_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F))
    (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' →
      (∀ i, log_house (f.coeff i) ≤ B') →
    ∃ (h_delta_2 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_delta_2 ≠ 0 ∧ u * f + w * Polynomial.derivative f =
        Polynomial.C h_delta_2 ∧
      log_house h_delta_2 ≤ 8 * q ^ 2 * (B' + 1)

def ideal_norm_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → eval_two_var_poly G x y ≠ 0 →
    ideal_log_norm_sum (Ideal.span {eval_two_var_poly G x y}) ≤
      finrank ℚ F * height_sum_def q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def projective_invariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    height_sum_def q G a₁ μ = height_sum_def q G a b

def dehomogenization_invariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), height_sum_def q (shear_map (j : 𝓞 F) G) (x + j * y) y =
      height_sum_def q G x y

def bivariate_house_mahler_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, log_house (G.coeff i) ≤ B) →
    log_house (eval_two_var_poly G x y) ≤ B + Real.log (q + 1) + q * max (log_house x) (log_house y)

def infinite_place_height_identity : Prop := height_log_norm_identity → height_sum_formula_height_bound_framework_4
def dehomogenize_preserves_ring_structure : Prop := shear_polynomial_properties → substitution_preserves_squarefree
def valuation_max_shift_identity : Prop := shear_polynomial_properties → dehomogenization_invariance

end bounded_height_framework.height_bound_framework
