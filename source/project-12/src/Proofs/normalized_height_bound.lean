import Proofs.diophantine_height_bounds_3
import Proofs.valuation_geometric_conditions

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main.Field
open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

section jacobian_height_bound
def auxiliary_height_bound_single (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ main_estimates_and_descent (e g) H ∧ aeval x H = 0) ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := logHeight₁ x / finrank ℚ F
def fiber_card {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)
def separable_polynomial_height_bound_field_height_bounds (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F,
      Polynomial.aeval x (f.map (Int.castRingHom ℚ)) ≠ 0 →
      (((f.map (Int.castRingHom ℚ)).natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ht x ≤
        (fiber_card fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (Polynomial.aeval x (f.map (Int.castRingHom ℚ))) < 1) / finrank ℚ F +
        (A f.natDegree H d n : ℝ) * (1 + Real.log |(discr F : ℝ)|)
def height_invariant_under_embedding_field_height_bounds_2 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (x : F),
  ht (i x) = ht x
def compositum_existence_property (G : ℕ → ℕ) : Prop := ∀ (m : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E],
  finrank ℚ F * finrank ℚ E ≤ m → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : F →+* M) (_ : E →+* M),
    number_field_degree_discriminant_bound m (G m * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|)) M
end jacobian_height_bound

def four_point_valuation_sum {F : Type} [Field F] [NumberField F] (s : Fin 4 → F) : ℝ := fiber_card fun v : HeightOneSpectrum (𝓞 F) =>
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
def bound (k n d : ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  5 * k + d * (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n * ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * g_of_n_fourth_power_product G n + 1)).sup fun p =>
    A p.1 (param_b_n_k_exp n) p.2 (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n)) * (1 + G' (d * g_of_n_fourth_power_product G n) * (1 + g_of_n_fourth_power_product G n)) + (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 7)
def bounded_model_framework (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), good_four_tuple s →
    (eighth_power_decomposition fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ (2 * quadratic_growth_bound_diophantine_approximation_framework_3 ((e 3 + 3) ^ 3) : ℕ) * four_point_valuation_sum s +
      bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A * (1 + Real.log |(discr F : ℝ)|)

section
variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {k : Type} [Field k]
structure Frame (s : Fin 4 → k) (b x y : k) : Prop where
  size : main_estimates_and_descent n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  irreducible_of_monic_mod_maximal : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (linear_2 c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  surjective_cover : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = linear_2 c z x y
  point : good_four_tuple s ∧ (∀ i, s i = b * linear_2 c 1 x y i) ∧ aeval ![x, y] Ψ = 0
def choice_admissibility : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ ∀ i, |f.coeff i| ≤ param_b_n_k_exp n
variable (Φ : MvPolynomial (Fin 2) k) (Q : k → Prop)
def singular_point_implication : Prop := ∀ x y : k, eval ![x, y] Φ = 0 → (eval ![x, y] (pderiv 1 Φ) = 0 ∨ ∃ i, linear_2 c 1 x y i = 0) →
  Polynomial.aeval x f = 0
structure CoveringStructure (L : Type) [Field L] [Algebra k L] (x y : L) : Prop where
  irreducible_of_monic_mod_maximal : Irreducible Φ ∧ Φ.totalDegree ≤ n
  inf : ∀ t : Polynomial k, t = aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) →
    t.natDegree = Φ.totalDegree ∧ t.Separable ∧ ∀ i, IsCoprime t (linear_2 c 0 1 Polynomial.X i)
  surjective_cover : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = linear_2 c z x y
  cover : choice_admissibility n f ∧ singular_point_implication c f Φ
  field : transcendental_degree_one_with_rational_algebraic k L ∧ Transcendental k x ∧ k⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Φ = 0 ∧ good_four_tuple (linear_2 c 1 x y)
def bounded_family_operations {L : Type} [Field L] [Algebra k L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ))
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ theory_with_continuous_lub k v ∧ (∃ t, valuation_int_part (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, (cl v).2 = 0 ∨ valuation_int_part (v (linear_2 c 1 x y (cl v).1)) = (cl v).2) ∧
  ∑ v ∈ T, 84 / index_divisor (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree
def divisibility_with_remainder (P : MvPolynomial (Fin 2) k) : Prop := valid_encoding_structure_conditional_midpoint_protocol n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, valid_encoding_structure_conditional_midpoint_protocol n k Q (Polynomial.aeval (X 0) (r j))) ∧
    Φ ∣ P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def witt_approximation_core : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => Φ ∣ P
  (∀ P ∈ [π, g, h], divisibility_with_remainder n f Φ Q P) ∧ (∀ i a j, divisibility_with_remainder n f Φ Q (E i a j)) ∧ valid_encoding_structure_conditional_midpoint_protocol n k Q A ∧ valid_encoding_structure_conditional_midpoint_protocol n k Q U ∧
  A.totalDegree + 2 * quadratic_growth_bound_diophantine_approximation_framework_3 n < quadratic_growth_bound_diophantine_approximation_framework_3 n * f.natDegree ∧ r.Monic ∧ valid_encoding_structure_conditional_midpoint_protocol n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * linear_2 c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (linear_2 c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ quadratic_growth_bound_diophantine_approximation_framework_3 n * E i a 6) * φ ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a) - π ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a) * E i a 5)
def factorization_property_field_height_bounds (P : MvPolynomial (Fin 2) k → Prop) : Prop := ∃ r ≤ n, ∃ Φ : Fin r → MvPolynomial (Fin 2) k,
  ∏ j, Φ j = map (Int.castRingHom k) Ψ ∧ ∀ j, P (Φ j)
end

def gaussian_space_structure (P : ∀ {F : Type} [Field F] [NumberField F], ℕ → MvPolynomial (Fin 2) ℤ → (Fin 4 → Fin 3 → ℤ) →
    (Fin 4 → F) → F → F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] n Ψ c (s : Fin 4 → F) b x y, Frame n Ψ c s b x y → P n Ψ c s x y

def twisted_all_steps_in_complement : Prop := ∀ e C, auxiliary_height_bound_single e C → ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), good_four_tuple s →
  (∃ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 ∧ main_estimates_and_descent (e 3) H ∧ aeval ![s 1 / s 0, s 2 / s 0] H = 0) ∨
    logHeight s ≤ 5 * four_point_valuation_sum s + 5 * C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) + finrank ℚ F * 20
def root_implies_frame : Prop := ∀ (F : Type) [Field F] [NumberField F] m (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → F), H ≠ 0 →
  main_estimates_and_descent m H → aeval ![s 1 / s 0, s 2 / s 0] H = 0 → good_four_tuple s → ∃ Ψ c b x y, Frame ((m + 3) ^ 3) Ψ c s b x y
def existence_of_solution_field_height_bounds : Prop := gaussian_space_structure fun n Ψ c _ _ _ => ∃ f, choice_admissibility n f ∧ singular_point_implication c f (map (Int.castRingHom ℂ) Ψ)
def matrix_split_data : Prop := gaussian_space_structure fun n Ψ c _ _ _ => ∀ f, choice_admissibility n f → singular_point_implication c f (map (Int.castRingHom ℂ) Ψ) →
  factorization_property_field_height_bounds n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), CoveringStructure n c f Φ L x y
def noetherian_fiberwise_analysis : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  CoveringStructure n c f Φ L x y → bounded_family_operations c f Φ x y ∨ eighth_power_decomposition fun i => algebraMap L (AlgebraicClosure L) (linear_2 c 1 x y i)
def analytic_inequality_bounds : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  CoveringStructure n c f Φ L x y → bounded_family_operations c f Φ x y → witt_approximation_core n c f Φ fun _ => True
def schneider_transcendence_height : Prop := gaussian_space_structure fun {F} _ _ _ Ψ c s _ _ => ∀ (L : Type) [Field L] [CharZero L] (x y : L),
  Transcendental ℚ x → aeval ![x, y] Ψ = 0 → eighth_power_decomposition (linear_2 c 1 x y) → eighth_power_decomposition fun i => algebraMap F (AlgebraicClosure F) (s i)
def descent_to_number_field : Prop := gaussian_space_structure fun n Ψ c _ _ _ => ∀ G f, height_aeval_bounds G → choice_admissibility n f →
  (factorization_property_field_height_bounds n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => witt_approximation_core n c f Φ fun _ => True) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), number_field_degree_discriminant_bound (g_of_n_fourth_power_product G n) (g_of_n_fourth_power_product G n) E ∧
    factorization_property_field_height_bounds n Ψ fun Φ : MvPolynomial (Fin 2) E => witt_approximation_core n c f Φ fun q => logHeight₁ q ≤ g_of_n_fourth_power_product G n
def permutation_agreement_data : Prop := ∀ n c f (E M : Type) [Field E] [Field M] (i : E →+* M) Φ (Q : E → Prop) (Q' : M → Prop),
  (∀ q, Q q → Q' (i q)) → witt_approximation_core n c f Φ Q → witt_approximation_core n c f (map i Φ) Q'
def height_ratio_monotonicity : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (s : Fin 4 → F),
  (∀ k, s k ≠ 0) → four_point_valuation_sum (i ∘ s) / finrank ℚ M ≤ four_point_valuation_sum s / finrank ℚ F
def height_bound_from_system : Prop := gaussian_space_structure fun {F} _ _ n _ c s x y => ∀ (J : ℕ) f Φ, choice_admissibility n f → eval ![x, y] Φ = 0 →
  (witt_approximation_core n c f Φ fun q => ht q ≤ J) → Polynomial.aeval x f ≠ 0 → ht x ≤ (J + polynomial_seventh_power_bound n) ^ 3 ∨
    quadratic_growth_bound_diophantine_approximation_framework_3 n * (fiber_card fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
        v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F + (quadratic_growth_bound_diophantine_approximation_framework_3 n + 1) * ht x ≤
      quadratic_growth_bound_diophantine_approximation_framework_3 n * four_point_valuation_sum s / finrank ℚ F + (J + polynomial_seventh_power_bound n) ^ 6 + quadratic_growth_bound_diophantine_approximation_framework_3 n * f.natDegree * ht x
def simultaneous_height_bounds : Prop := gaussian_space_structure fun {F} _ _ n _ _ s x _ => logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2) ∧
  ∀ f, choice_admissibility n f → Polynomial.aeval x f = 0 → ht x ≤ polynomial_seventh_power_bound n

def universal_sum_bound : Prop := polynomial_bound_char_zero → bounded_valuations_implies_structure_valuation_derivation_framework → valuation_geometric_conditions.transcendental_ratio_implies_algebraic_independence_valuation_geometric_conditions → noetherian_fiberwise_analysis
def field_long_implication : Prop := ∀ e C G G' A, auxiliary_height_bound_single e C → separable_polynomial_height_bound_field_height_bounds A → height_aeval_bounds G → compositum_existence_property G' → height_invariant_under_embedding_field_height_bounds_2 → twisted_all_steps_in_complement → root_implies_frame →
  existence_of_solution_field_height_bounds → matrix_split_data → noetherian_fiberwise_analysis → analytic_inequality_bounds → schneider_transcendence_height → descent_to_number_field → permutation_agreement_data → height_ratio_monotonicity → height_bound_from_system → simultaneous_height_bounds → bounded_model_framework e C G G' A

end bounded_height_framework.valuation_dichotomy_main.Field
