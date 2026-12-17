import Proofs.shear_height_approximation

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

def height_sum_formula_height_bound_framework_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def auxiliary_approximation_existence_height_bound_framework_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ μ : 𝓞 F, μ ≠ 0 ∧ a₁ * b = μ * a ∧
    (∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, μ}) : ℝ) ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F

def height_lower_bound_from_upper_height_bound_framework_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (∀ w : InfinitePlace F, Real.log (max (w (x : F)) (w (y : F))) ≤ diophantine_approximation_height_bounds.ht ((x : F) / y) + discr_log_bound_height_bound_monomial_system F) →
  ∀ w : InfinitePlace F, diophantine_approximation_height_bounds.ht ((x : F) / y) - finrank ℚ F * discr_log_bound_height_bound_monomial_system F ≤ Real.log (max (w (x : F)) (w (y : F)))

def infinite_place_poly_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ), (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ eval_two_var_poly G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w ((x : F) + j * y))

def shear_polynomial_properties : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (eval_succ_poly j G).IsHomogeneous q) ∧
  (∀ x y : R, eval_two_var_poly (eval_succ_poly j G) (x + j * y) y = eval_two_var_poly G x y) ∧
  eval_two_var_poly (eval_succ_poly j G) 0 1 = eval_two_var_poly G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (eval_succ_poly j G) = eval_succ_poly (f j) (map f G)) ∧
  eval_succ_poly (-j) (eval_succ_poly j G) = G

def substitution_preserves_squarefree : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (eval_succ_poly j G)

def substituted_coefficient_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, log_house (G.coeff i) ≤ B) →
    ∀ i, log_house ((eval_succ_poly (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def reversal_coefficient_formula : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R), G.IsHomogeneous q →
  (∀ i, (dehomogenize_mvpoly G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), dehomogenize_mvpoly (map f G) = (dehomogenize_mvpoly G).map f

def reversal_degree_separability : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → eval_two_var_poly G 0 1 ≠ 0 →
    (dehomogenize_mvpoly G).natDegree = q ∧ (dehomogenize_mvpoly G).Separable

def bezout_identity_for_separable_polynomial : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F)) (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' → (∀ i, log_house (f.coeff i) ≤ B') →
    ∃ (h_delta_3 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_delta_3 ≠ 0 ∧ u * f + w * Polynomial.derivative f = Polynomial.C h_delta_3 ∧
      log_house h_delta_3 ≤ 8 * q ^ 2 * (B' + 1)

def root_of_unity_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F ∧
    log_house (y * ζ ^ r) ≤ place_weight_place_norm_weight_bound y / finrank ℚ F + r * discr_log_bound_height_bound_monomial_system F ∧
    log_house α ≤ (log_house y - place_weight_place_norm_weight_bound y / finrank ℚ F) / r + finrank ℚ F * discr_log_bound_height_bound_monomial_system F

def height_one_prime_valuations : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → eval_two_var_poly G x y ≠ 0 →
    ideal_log_norm_sum (Ideal.span {eval_two_var_poly G x y}) ≤
      finrank ℚ F * height_sum_def q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def evaluation_height_invariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    height_sum_def q G a₁ μ = height_sum_def q G a b

def evaluation_height_substitution_invariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), height_sum_def q (eval_succ_poly (j : 𝓞 F) G) (x + j * y) y = height_sum_def q G x y

def bivariate_house_mahler_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, log_house (G.coeff i) ≤ B) →
    log_house (eval_two_var_poly G x y) ≤ B + Real.log (q + 1) + q * max (log_house x) (log_house y)

def infinite_place_height_identity : Prop := height_log_norm_identity → height_sum_formula_height_bound_framework_4
def prop_implication_b_height_bound_framework_4 : Prop := minkowski_existence → height_sum_formula_height_bound_framework_4 → auxiliary_approximation_existence_height_bound_framework_4
def discr_log_bound_nonneg : Prop := height_sum_formula_height_bound_framework_4 → height_lower_bound_from_upper_height_bound_framework_4
def dehomogenize_preserves_ring_structure : Prop := shear_polynomial_properties → substitution_preserves_squarefree
def house_infinite_place_bounds : Prop := minkowski_existence → height_axiom_system_algebraic_height_and_house_bound → root_of_unity_approximation
def valuation_max_shift_identity : Prop := shear_polynomial_properties → evaluation_height_substitution_invariance

end bounded_height_framework.height_bound_framework
