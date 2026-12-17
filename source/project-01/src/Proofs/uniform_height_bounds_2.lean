import Proofs.abc_bounded_height_conjecture

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField IsDedekindDomain Module

def normalized_log_discriminant_algebraic_number_theory_minkowski (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def auxiliary_bound_gaussian_theta_transformations (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + normalized_log_discriminant_algebraic_number_theory_minkowski F)

def height_upper_bound_with_error_term (ε : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    diophantine_approximation_height_bounds.ht x ≤ (1 + ε) * diophantine_approximation_height_bounds.normalized_varying_places_height x + auxiliary_bound_gaussian_theta_transformations B F

def uniform_height_approximation (B : ℕ → ℕ) : Prop := ∀ n : ℕ, height_upper_bound_with_error_term (1 / (n + 1)) (B n)

def computable_height_bound_for_all_degrees (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, diophantine_approximation_height_bounds.tale_point_data d (1 / (n + 1)) (A n)

def number_field_height_descent : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, diophantine_approximation_height_bounds.tale_point_data d ε A

def computable_existential_bound : Prop := ∃ A : ℕ → ℕ, Computable A ∧ computable_height_bound_for_all_degrees A

def valuation_sum_over_height_one_spectrum {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def diophantine_approximation_bound_algebraic_number_theory_minkowski (q : ℕ) (δ : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → B * H + auxiliary_bound_gaussian_theta_transformations B F ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * diophantine_approximation_height_bounds.ht ((a : F) / b) ≤ valuation_sum_over_height_one_spectrum q G a b

def uniform_diophantine_bound (B : ℕ → ℕ → ℕ) : Prop := ∀ q n : ℕ, 3 ≤ q → diophantine_approximation_bound_algebraic_number_theory_minkowski q (1 / (n + 1)) (B q n)

def cubic_implies_height_approximation : Prop := ∀ n B : ℕ, diophantine_approximation_bound_algebraic_number_theory_minkowski 3 (1 / ((n + 1 : ℕ) + 1)) B → height_upper_bound_with_error_term (1 / (n + 1)) B

def bound_by_factorial_log_discriminant_algebraic_number_theory_minkowski_2 : Prop := ∀ (B : ℕ) (F : Type) [Field F] [NumberField F],
  auxiliary_bound_gaussian_theta_transformations B F ≤ (9 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|)

def properties_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F ∧
  (∀ B B' : ℕ, B ≤ B' → auxiliary_bound_gaussian_theta_transformations B F ≤ auxiliary_bound_gaussian_theta_transformations B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ auxiliary_bound_gaussian_theta_transformations B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ auxiliary_bound_gaussian_theta_transformations B F) ∧
  ∀ B c : ℕ, c * auxiliary_bound_gaussian_theta_transformations B F ≤ auxiliary_bound_gaussian_theta_transformations (c * B) F

theorem dominated_by_factorial_bound (h : bound_by_factorial_log_discriminant_algebraic_number_theory_minkowski_2) {B : ℕ → ℕ} (hB : uniform_height_approximation B) :
    computable_height_bound_for_all_degrees fun n => 9 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  have h2 := hB n F x h0 h1
  have h3 := h (B n) F
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski
