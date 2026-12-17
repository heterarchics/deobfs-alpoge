module
public import Proofs.rational_points_bound
public import Proofs.vojta_inequality_conjecture

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField Height IsDedekindDomain Real Module MvPolynomial diophantine_approximation_height_bounds

def rational_height_max (x : ℚ) : ℕ := max x.num.natAbs x.den

def weierstrass_from_polynomial (f : Polynomial ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (f.coeff 2 : ℚ)
  a₃ := 0
  a₄ := (f.coeff 1 : ℚ)
  a₆ := (f.coeff 0 : ℚ)

def affine_point_x_coord_valuation_height_bounds_5_4 {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

def polynomial_iterate (φ : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | i + 1 => φ.comp (polynomial_iterate φ i)

def no_iterate_equals_alpha_at_critical (φ : Polynomial ℤ) (α : ℤ) : Prop :=
  ∀ c : ℂ, Polynomial.aeval c (Polynomial.derivative φ) = 0 → ∀ k : ℕ, 1 ≤ k →
    Polynomial.aeval c (polynomial_iterate φ k) ≠ (α : ℂ)

def diophantine_approximation_bound_valuation_height_bounds_5_7 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ c > (0 : ℝ),
      ∀ a b a' b' : ℤ, IsCoprime a b → IsCoprime a' b' → b ≠ 0 → b' ≠ 0 →
        homogenized_polynomial_value f a b ≠ 0 → homogenized_polynomial_value g a' b' ≠ 0 → eval ![(a / b : ℚ), (a' / b' : ℚ)] G ≠ 0 →
          c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) *
              max |(a' : ℝ)| |(b' : ℝ)| ^ ((g.natDegree : ℝ) - 1 - ε) ≤
            (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b * (b' * homogenized_polynomial_value g a' b')).natAbs : ℝ)

def denominator_gcd_bound : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y x' y' : ℚ,
      y ^ 2 = Polynomial.aeval x f → y' ^ 2 = Polynomial.aeval x' g → eval ![x, x'] G ≠ 0 →
        (Nat.gcd x.den x'.den : ℝ) ≤ C * ((rational_height_max x : ℝ) * rational_height_max x') ^ ε

def denominator_log_subquadratic : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ (P : (weierstrass_from_polynomial f).toAffine.Point) (Q : (weierstrass_from_polynomial g).toAffine.Point),
      (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
        {n : ℕ | n • P ≠ 0 ∧ n • Q ≠ 0 ∧ eval ![affine_point_x_coord_valuation_height_bounds_5_4 (n • P), affine_point_x_coord_valuation_height_bounds_5_4 (n • Q)] G = 0}.Finite) →
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, n • P ≠ 0 → n • Q ≠ 0 →
        log (Nat.gcd (affine_point_x_coord_valuation_height_bounds_5_4 (n • P)).den (affine_point_x_coord_valuation_height_bounds_5_4 (n • Q)).den : ℝ) ≤ ε * (n : ℝ) ^ 2

def elliptic_curve_diophantine_approximation : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ S : Finset ℕ, ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y u : ℚ,
      y ^ 2 = Polynomial.aeval x f → u ≠ 0 → (u.num * u.den).natAbs.primeFactors ⊆ S →
        eval ![x, u] G ≠ 0 →
          (Int.gcd x.den (u.num - u.den) : ℝ) ≤ C * ((rational_height_max x : ℝ) * rational_height_max u) ^ ε

def rational_gcd_approximation_bound : Prop :=
  ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x x' : ℚ, eval ![x, x'] G ≠ 0 →
    (Int.gcd (x.num - x.den) (x'.num - x'.den) : ℝ) ≤
      C * radical_diophantine_approximation_height_bounds (x.num * x.den * (x'.num * x'.den)).natAbs * ((rational_height_max x : ℝ) * rational_height_max x') ^ ε

def recurrence_sequence_gcd_log_bound : Prop :=
  ∀ (φ ψ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ψ.natDegree = d →
    ∀ α β x₀ x₀' : ℤ, no_iterate_equals_alpha_at_critical φ α → no_iterate_equals_alpha_at_critical ψ β →
    (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
      {n : ℕ | eval ![(((polynomial_iterate φ n).eval x₀ : ℤ) : ℚ), (((polynomial_iterate ψ n).eval x₀' : ℤ) : ℚ)] G = 0}.Finite) →
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      log (Int.gcd ((polynomial_iterate φ n).eval x₀ - α) ((polynomial_iterate ψ n).eval x₀' - β) : ℝ) ≤ ε * (d : ℝ) ^ n

def bivariate_polynomial_gcd_bound : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ a a' : ℤ,
      eval ![(a : ℚ), (a' : ℚ)] G ≠ 0 →
        (Int.gcd (f.eval a) (g.eval a') : ℝ) ≤ C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) ∧
          |((f.eval a * g.eval a' : ℤ) : ℝ)| ≤
            C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) *
              radical_diophantine_approximation_height_bounds (f.eval a * g.eval a').natAbs

def uniform_growth_implies_diophantine_approximation : Prop := uniform_linear_growth_bound → diophantine_approximation_bound_valuation_height_bounds_5_7

def uniform_growth_implies_denominator_gcd_bound : Prop := uniform_linear_growth_bound → denominator_gcd_bound

def uniform_growth_implies_subquadratic_denominator : Prop := uniform_linear_growth_bound → denominator_log_subquadratic

def implies_elliptic_curve_approximation : Prop := uniform_linear_growth_bound → elliptic_curve_diophantine_approximation

def implies_rational_gcd_bound : Prop := uniform_linear_growth_bound → rational_gcd_approximation_bound

def implies_recurrence_gcd_bound : Prop := uniform_linear_growth_bound → recurrence_sequence_gcd_log_bound

def implies_bivariate_gcd_bound : Prop := uniform_linear_growth_bound → bivariate_polynomial_gcd_bound

namespace pair_decomposition_height_bounds

open mordell_heights_and_laurent_derivatives

section Defs

def discriminant_like_multivariate_polynomial (N k : ℕ) (S : Fin k → Finset (Fin N)) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (embed_first_block (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (embed_first_block (k := k) p.1) - X (embed_first_block (k := k) p.2))) *
    ∏ i : Fin k, ∏ a ∈ S i, (X (embed_second_block (N := N) i) - X (embed_first_block (k := k) a))

variable {L : Type} [Field L]

def inverse_shift_map {N : ℕ} (A : Finset (Fin N)) (e : Fin N → L) (x : L) : Fin N → L :=
  fun a => if a ∈ A then (x - e a)⁻¹ else 0

def restricted_height_sum_pair_decomposition_height_bounds [NumberField L] {N k : ℕ} (S : Fin k → Finset (Fin N)) (e : Fin N → L)
    (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨
      (∃ i, 1 < v.valuation L (x i)) ∨ (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨
      ∃ i, ∃ a ∈ S i, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def pair_satisfaction_condition_pair_decomposition_height_bounds {N k m : ℕ} (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = prepend_one_append E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k),
      Q.shift_deriv (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) F

def nonvanishing_of_special_polynomials : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (K : Type) [Field K] [CharZero K]
    (E : Fin N → K) (Y : Fin k → K) (I : Fin m → Fin N), prime_ideal_conditions P →
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K) = P →
    AlgebraicIndependent ℚ (Fin.append (E ∘ I) Y) →
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) →
      aeval (prepend_one_append E Y) (row_add_scaled N k) ≠ 0 ∧
        ∀ S : Fin k → Finset (Fin N), aeval (prepend_one_append E Y) (discriminant_like_multivariate_polynomial N k S) ≠ 0

def existence_of_pair_decomposition : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)), prime_ideal_conditions P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N)
      (hM : Q.M = N + k) (hn : Q.n = m + k), pair_satisfaction_condition_pair_decomposition_height_bounds (discriminant_like_multivariate_polynomial N k S) P Q E Y I hM hn

def main_implication_chain_1_pair_decomposition_height_bounds : Prop := pair_existence → nonvanishing_of_special_polynomials → existence_of_pair_decomposition

def pair_separation_property_pair_decomposition_height_bounds : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), prime_ideal_conditions P → pair_satisfaction_condition_pair_decomposition_height_bounds (discriminant_like_multivariate_polynomial N k S) P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.unit_condition b q (E a)) ∧ ∀ i, ∀ a ∈ S i, Q.unit_condition b q (Y i - E a)

def pair_product_formula : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), prime_ideal_conditions P → pair_satisfaction_condition_pair_decomposition_height_bounds F P Q E Y I hM hn →
      ∀ α : Fin k → Fin N,
        Q.determinant_ratio (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
          (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def main_implication_chain_2_pair_decomposition_height_bounds : Prop := pair_determinant_formula → nonvanishing_of_special_polynomials → pair_product_formula

def nonvanishing_with_embedding : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), prime_ideal_conditions P → pair_satisfaction_condition_pair_decomposition_height_bounds F P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.FinitelyGeneratedSubalgebra f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), ideal_vanishes_at_height_bounds_special_sets P e →
            ring_hom_from_pq G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.x_map_in_span_singleton _⟩ = prepend_one_append e x i

def main_implication_chain_3_pair_decomposition_height_bounds : Prop := pair_polynomial_existence → nonvanishing_of_special_polynomials → nonvanishing_with_embedding

def height_bound_from_pair : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), prime_ideal_conditions P → pair_satisfaction_condition_pair_decomposition_height_bounds (discriminant_like_multivariate_polynomial N k S) P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.FinitelyGeneratedSubalgebra f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.x_map_in_span_singleton _⟩ = prepend_one_append e x i) →
        distinct_nonzero_tuple e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
          Q.defect_sum (fun i => φ ⟨Q.x i, U.x_map_in_span_singleton i⟩) ≤ restricted_height_sum_pair_decomposition_height_bounds S e x

def approximation_with_error_bound_pair_decomposition_height_bounds (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), prime_ideal_conditions P →
    ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d →
        ∀ (e : Fin N → L) (x : Fin k → L), ideal_vanishes_at_height_bounds_special_sets P e → distinct_nonzero_tuple e →
          (∀ i, ∀ a ∈ S i, x i ≠ e a) → ring_hom_from_pq G e x ≠ 0 →
            ∑ i, normalized_log_height_height_bounds_special_sets (inverse_shift_map (S i) e (x i)) ≤
              restricted_height_sum_pair_decomposition_height_bounds S e x + ε * normalized_log_height_height_bounds_special_sets (prepend_one_append e x) + err d C (log |(discr L : ℝ)|)

def main_theorem_conclusion_pair_decomposition_height_bounds : Prop :=
  existence_of_pair_decomposition → pair_separation_property_pair_decomposition_height_bounds → pair_product_formula → log_height_bound_theta → height_bound_from_pair →
    nonvanishing_with_embedding →
      (affine_slope_growth_bound_diophantine_approximation_height_bounds → approximation_with_error_bound_pair_decomposition_height_bounds linear_bound_t_over_d_plus_c) ∧ (uniform_linear_growth_bound → approximation_with_error_bound_pair_decomposition_height_bounds scaled_one_plus_t)

def height_lower_bound_for_avoiding : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    Set.InjOn e A → ∃ C : ℝ, ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x - C ≤ normalized_log_height_height_bounds_special_sets (inverse_shift_map A e x)

def height_upper_bound_sum : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L), ∃ C : ℝ,
    ∀ x : Fin k → L, normalized_log_height_height_bounds_special_sets (prepend_one_append e x) ≤ ∑ i, ht (x i) + C

def height_bound_rational_points : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L) (S : Fin k → Finset (Fin N))
    (F : Fin k → Polynomial ℤ), distinct_nonzero_tuple e → (∀ i, F i ≠ 0) →
    (∀ i, ∀ a ∈ S i, Polynomial.aeval (e a) (F i) = 0) → ∃ C : ℝ,
      ∀ a b : Fin k → ℤ, (∀ i, b i ≠ 0) → (∀ i, IsCoprime (a i) (b i)) →
        (∀ i, homogenized_polynomial_value (F i) (a i) (b i) ≠ 0) →
          restricted_height_sum_pair_decomposition_height_bounds S e (fun i => (a i : L) / b i) ≤
            log (radical_diophantine_approximation_height_bounds (∏ i, b i * homogenized_polynomial_value (F i) (a i) (b i)).natAbs) + C

def rational_polynomial_nonvanishing_transfer : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (G : MvPolynomial (Fin k) L), G ≠ 0 →
    ∃ G' : MvPolynomial (Fin k) ℚ, G' ≠ 0 ∧
      ∀ x : Fin k → ℚ, eval x G' ≠ 0 → eval (fun i => (x i : L)) G ≠ 0

def adjoin_height_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : ℚ), ht (x : L) = log (rational_height_max x : ℝ)

def separable_polynomial_shift_existence : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable →
    ∃ (c : ℤ) (L : Type) (_ : Field L) (_ : NumberField L) (N : ℕ) (e : Fin N → L)
      (A B : Finset (Fin N)), distinct_nonzero_tuple e ∧ A.card = f.natDegree ∧ B.card = g.natDegree ∧
      (∀ a ∈ A, Polynomial.aeval (e a) (f.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      (∀ a ∈ B, Polynomial.aeval (e a) (g.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      ∀ a b : ℤ, homogenized_polynomial_value (f.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = homogenized_polynomial_value f a b ∧
        homogenized_polynomial_value (g.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = homogenized_polynomial_value g a b

def eight_hypothesis_chain_to_gcd_bound : Prop :=
  approximation_with_error_bound_pair_decomposition_height_bounds scaled_one_plus_t → height_lower_bound_for_avoiding → height_upper_bound_sum → height_bound_rational_points →
    rational_polynomial_nonvanishing_transfer → adjoin_height_bound → separable_polynomial_shift_existence → diophantine_approximation_bound_valuation_height_bounds_5_7

def prop_multiplicative_height_properties : Prop :=
  ∀ u v : ℤ, u ≠ 0 → v ≠ 0 →
    radical_diophantine_approximation_height_bounds (u * v).natAbs * Int.gcd u v ≤ (u * v).natAbs ∧
      radical_diophantine_approximation_height_bounds (u * v).natAbs ≤ radical_diophantine_approximation_height_bounds u.natAbs * radical_diophantine_approximation_height_bounds v.natAbs ∧
      radical_diophantine_approximation_height_bounds (u ^ 2).natAbs = radical_diophantine_approximation_height_bounds u.natAbs ∧ radical_diophantine_approximation_height_bounds u.natAbs ≤ u.natAbs

def prop_cubic_diophantine_height_bound : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → ∃ C : ℝ, ∀ x y : ℚ,
    y ^ 2 = Polynomial.aeval x f → ∃ b w : ℤ, (x.den : ℤ) = b ^ 2 ∧
      homogenized_polynomial_value f x.num x.den = w ^ 2 ∧ |((b * w : ℤ) : ℝ)| ≤ C * (rational_height_max x : ℝ) ^ 2

def three_hypothesis_chain_to_jumping_height : Prop :=
  diophantine_approximation_bound_valuation_height_bounds_5_7 → prop_multiplicative_height_properties → prop_cubic_diophantine_height_bound → denominator_gcd_bound

def prop_jumping_height_bound : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ P : (weierstrass_from_polynomial f).toAffine.Point, ∃ C : ℝ, ∀ n : ℕ,
      log (rational_height_max (affine_point_x_coord_valuation_height_bounds_5_4 (n • P)) : ℝ) ≤ C * ((n : ℝ) ^ 2 + 1)

def two_hypothesis_chain_to_subquadratic_denominator : Prop :=
  denominator_gcd_bound → prop_jumping_height_bound → denominator_log_subquadratic

def three_hypothesis_chain_to_elliptic_approximation : Prop :=
  diophantine_approximation_bound_valuation_height_bounds_5_7 → prop_multiplicative_height_properties → prop_cubic_diophantine_height_bound → elliptic_curve_diophantine_approximation

def two_hypothesis_chain_to_rational_gcd_bound : Prop := diophantine_approximation_bound_valuation_height_bounds_5_7 → prop_multiplicative_height_properties → rational_gcd_approximation_bound

def prop_iterated_polynomial_separability : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ α : ℤ, no_iterate_equals_alpha_at_critical φ α →
    ∀ i : ℕ, 1 ≤ i →
      ((polynomial_iterate φ i - Polynomial.C α).map (Int.castRingHom ℚ)).Separable ∧
        (polynomial_iterate φ i - Polynomial.C α).natDegree = d ^ i

def prop_iterated_polynomial_eval_growth : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ x₀ : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    log (max |(((polynomial_iterate φ n).eval x₀ : ℤ) : ℝ)| 1) ≤ C * (d : ℝ) ^ n

def five_hypothesis_chain_to_recurrence_gcd_bound : Prop :=
  diophantine_approximation_bound_valuation_height_bounds_5_7 → prop_multiplicative_height_properties → prop_iterated_polynomial_separability → prop_iterated_polynomial_eval_growth → recurrence_sequence_gcd_log_bound

def two_hypothesis_chain_to_bivariate_gcd_bound : Prop := diophantine_approximation_bound_valuation_height_bounds_5_7 → prop_multiplicative_height_properties → bivariate_polynomial_gcd_bound

end pair_decomposition_height_bounds

end valuation_height_bounds_4
