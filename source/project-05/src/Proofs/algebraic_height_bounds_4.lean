module
public import Proofs.bounded_height_definitions

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

def height_bound_polynomial_evaluation_algebraic_height_bounds_2_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : F[X]) (n : ℕ) (b : ℝ) (x : F), P.natDegree ≤ n →
    (∀ k, ht (P.coeff k) ≤ b) → ht (P.eval x) ≤ n * ht x + (n + 1) * (b + 1)

def height_rational_characterization_algebraic_height_bounds_2_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : ℚ) (g : ℕ),
    (prop_rational_bounded_by_g g q → ht (q : F) ≤ g) ∧ (ht (q : F) ≤ g → prop_rational_bounded_by_g (3 ^ g) q)

def height_bound_from_minimal_polynomial : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (P : F[X])
    (n : ℕ) (b : ℝ) (ρ : L), P ≠ 0 → P.natDegree ≤ n → (∀ k, ht (P.coeff k) ≤ b) →
      aeval ρ P = 0 → ht ρ ≤ 2 * (n + 1) * b + 1

def finite_exceptional_set_for_heights_algebraic_height_bounds_2_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Finset F) (b : ℝ), (∀ y ∈ Y, ht y ≤ b) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), sum_log_abs_norm_valuation_height_bounds_5 S ≤ 2 * Y.card * b ∧
      ∀ v ∉ S, ∀ y ∈ Y, y ≠ 0 → v.valuation F y = 1

def height_bound_linear_system_solution : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (M : Matrix ι κ F) (c : ι → F) (b : ℝ), 0 ≤ b → (∀ i j, ht (M i j) ≤ b) →
      (∀ i, ht (c i) ≤ b) → (∃ x, M.mulVec x = c) → ∃ x, M.mulVec x = c ∧
        ∀ j, ht (x j) ≤ (8 * ((Fintype.card κ : ℝ) + 1)) ^ Fintype.card ι * (b + 1)

def height_bound_polynomial_product_coefficients : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Multiset F) (b : ℝ), 0 ≤ b → (∀ r ∈ s, ht r ≤ b) →
    ∀ k, ht ((s.map fun r => X - C r).prod.coeff k) ≤ 2 ^ s.card * (b + 1)

def mul_height_bound_log_inequality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (p : ι → MvPolynomial (Fin 2) F) (n : ℕ) (b : ℝ), 0 ≤ b → (∀ j, (p j).totalDegree ≤ n) →
      (∀ j m, ht ((p j).coeff m) ≤ b) → Real.log (max (Height.mulHeightBound p) 1) ≤
        finrank ℚ F * (((n : ℝ) + 1) ^ 2 * (1 + Fintype.card ι * b))

def height_bounded_bezout_coefficients (G : ℕ → ℕ) : Prop :=
  ∀ (g k : ℕ) (F : Type) [Field F] [NumberField F] (A B D : F[X]), k ≤ g → poly_height_bounded_by g A →
    poly_height_bounded_by g B → poly_height_bounded_by g D →
    (∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ u * A + v * B = D) →
      ∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ poly_height_bounded_by (G g) u ∧
        poly_height_bounded_by (G g) v ∧ u * A + v * B = D

def lift_implies_height_bounded_bezout : Prop := ∀ G G', Lift G G' → height_bound_linear_system_solution → height_bounded_bezout_coefficients G'

def height_bounded_coprime_coefficients (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), poly_height_bounded_by g A →
    poly_height_bounded_by g B → IsCoprime A B →
      ∃ u v : F[X], poly_height_bounded_by (G g) u ∧ poly_height_bounded_by (G g) v ∧ u * A + v * B = 1

def height_bounded_quotient (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A q : F[X]), A ≠ 0 → poly_height_bounded_by g A →
    poly_height_bounded_by g (A * q) → poly_height_bounded_by (G g) q

def lift_implies_coprime_and_quotient_height : Prop :=
  ∀ G G', Lift G G' → height_bounded_bezout_coefficients G → height_bounded_coprime_coefficients G' ∧ height_bounded_quotient G'

def height_bounded_factor (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P Q : F[X]), P ≠ 0 → poly_height_bounded_by g P →
    Q.Monic → Q ∣ P → poly_height_bounded_by (G g) Q

def lift_implies_height_bounded_factor : Prop :=
  ∀ G G', Lift G G' → height_bound_from_minimal_polynomial → height_bound_polynomial_product_coefficients → height_bounded_factor G'

def height_bounded_minpoly_integer_lift (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (α : F), finrank ℚ F ≤ g → ht α ≤ g →
    ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧ int_poly_bounded_by (G g) f ∧
      f.map (Int.castRingHom ℚ) = C c * minpoly ℚ α

def lift_implies_height_bounded_minpoly : Prop := ∀ G G', Lift G G' → height_bounded_minpoly_integer_lift G'

def height_bounded_separable_integer_lift (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : F[X]), finrank ℚ F ≤ g →
    poly_height_bounded_by g P → P.Separable → ∃ f : ℤ[X], int_poly_bounded_by (G g) f ∧
      (f.map (Int.castRingHom ℚ)).Separable ∧ P ∣ f.map (Int.castRingHom F)

def degree_bound_algebraic_identities : Prop :=
  ∀ G G', Lift G G' → height_bound_from_minimal_polynomial → height_bounded_minpoly_integer_lift G → height_bounded_separable_integer_lift G'

def bounded_log_height_encard (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    {x : F | ht x ≤ g}.encard ≤ G g

def bounded_polynomial_height : Prop := ∀ G G', Lift G G' → height_bounded_minpoly_integer_lift G → bounded_log_height_encard G'

def height_bounded_polynomial_substitution (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F)
    (Q : Fin 2 → MvPolynomial (Fin 2) F), mv_poly_height_bounded_by g P → (∀ i, mv_poly_height_bounded_by g (Q i)) →
      mv_poly_height_bounded_by (G g) (MvPolynomial.bind₁ Q P)

def lift_implies_height_bounded_substitution : Prop := ∀ G G', Lift G G' → height_bounded_polynomial_substitution G'

def multivariate_bogomolny_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : MvPolynomial (Fin 2) ℚ), Q ≠ 0 → Q.totalDegree ≤ g →
    (∀ m, prop_rational_bounded_by_g g (Q.coeff m)) → ∀ t : Fin 2 → ℚ, MvPolynomial.eval t Q = 0 →
      bounded_algebraic_dependence (G g) t

def lift_preserves_multivariate_property : Prop := ∀ G G', Lift G G' → multivariate_bogomolny_property G'

def univariate_bogomolny_bound (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : F[X]), g₀ ≤ g → poly_height_bounded_by g P → P.Separable → ∀ x : F, P.eval x ≠ 0 →
    ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ normalized_log_height_at P x + G g

def lift_preserves_univariate_bound : Prop :=
  ∀ G G', Lift G G' → height_bound_polynomial_evaluation_algebraic_height_bounds_2_2 → height_bound_from_minimal_polynomial → height_bounded_separable_integer_lift G → height_bounded_quotient G →
    ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ), finrank ℚ F ≤ g₀ → number_field_height_property F G g₀ →
      univariate_bogomolny_bound F G' g₀

def set_bogomolny_bound (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (R : Finset F), g₀ ≤ g → R.card ≤ g → (∀ ρ ∈ R, ht ρ ≤ g) → ∀ x ∉ R,
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ normalized_log_height_avoiding R x + G g

def univariate_implies_set_bound : Prop :=
  ∀ G G', Lift G G' → height_bound_polynomial_product_coefficients → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    univariate_bogomolny_bound F G g₀ → set_bogomolny_bound F G' g₀

def computability_of_transform : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ,
    (Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) → Computable (four_arg_sum_bound A)

def computability_of_height_functions : Prop :=
  ∀ G : ℕ → ℕ, Computable G → (∀ k, Computable (iterate_power G k)) ∧ Computable (iterated_99_composition G)

end valuation_height_bounds_4.algebraic_height_bounds
