module
public import Proofs.vojta_height_conjectures
public import Proofs.binary_form_height_bound
public import Proofs.diophantine_approx_bound_6
public import Proofs.abc_conjecture_fermat

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def cubic_sqrt_height_bound : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ ((1 : ℝ) / 2 - ε) ≤ (radical_diophantine_approximation_height_bounds b.natAbs : ℝ)

def cubic_sqrt_height_bound_alt : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ (1 - ε) ≤ (b : ℝ) ^ 2

def cubic_finite_with_prime_restriction : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ S : Finset ℕ,
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ ∀ p ∈ t.2.1.natAbs.primeFactors, p ∈ S}.Finite

def cubic_finite_with_condition : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ squarefree_2 t.2.1}.Finite

def implies_cubic_sqrt_height_bound : Prop := three_ideal_height_bound → cubic_sqrt_height_bound

def implies_cubic_sqrt_height_bound_alt : Prop := three_ideal_height_bound → cubic_sqrt_height_bound_alt

def implies_cubic_finite_prime_restriction : Prop := three_ideal_height_bound → cubic_finite_with_prime_restriction

def implies_cubic_finite_with_condition : Prop := three_ideal_height_bound → cubic_finite_with_condition

def partition_degree_bounds : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m → ∀ ε > (0 : ℝ), ∃ C : ℝ,
      ∀ a b d y : ℤ, IsCoprime a b → homogenized_polynomial_value f a b ≠ 0 → d * y ^ m = homogenized_polynomial_value f a b →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m - ε) ≤
          C * |(d : ℝ)| ^ (1 - 1 / (m : ℝ))

def high_degree_finite_rational_points : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree →
    {p : ℚ × ℚ | p.2 ^ 2 = aeval p.1 f}.Finite

def high_degree_finite_mth_power_solutions : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ) (d : ℤ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m →
      {q : ℤ × ℤ | IsCoprime q.1 q.2 ∧ homogenized_polynomial_value f q.1 q.2 ≠ 0 ∧
        ∃ y : ℤ, d * y ^ m = homogenized_polynomial_value f q.1 q.2}.Finite

open Classical in
def squarefree_counting_bound_valuation_height_bounds_5 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree → ∀ ε > (0 : ℝ), ∃ C : ℝ,
    ∀ X : ℕ, 1 ≤ X →
      ((((Finset.Icc (-(X : ℤ)) X).filter fun d : ℤ => Squarefree d ∧
        ∃ a b y : ℤ, IsCoprime a b ∧ y ≠ 0 ∧ d * y ^ 2 = homogenized_polynomial_value f a b).card : ℕ) : ℝ) ≤
          C * (X : ℝ) ^ (2 / ((f.natDegree : ℝ) - 4) + ε)

def implies_generalized_height_bound : Prop := three_ideal_height_bound → partition_degree_bounds

def implies_high_degree_finite_rational_points : Prop := three_ideal_height_bound → high_degree_finite_rational_points

def implies_high_degree_finite_mth_power : Prop := three_ideal_height_bound → high_degree_finite_mth_power_solutions

def abc_implies_lower_bound_on_prime_factors : Prop := three_ideal_height_bound → squarefree_counting_bound_valuation_height_bounds_5

def rising_factorial_product (k n : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i)

def omega_lower_bound_rising_factorial : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ (radical_diophantine_approximation_height_bounds (rising_factorial_product k n) : ℝ)

def log_omega_lower_bound_rising_factorial : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((k : ℝ) - 1 - ε) * log n / log 4 ≤ (largest_prime_factor (rising_factorial_product k n) : ℝ)

def finite_n_where_rising_factorial_is_power : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | 1 ≤ n ∧ squarefree_2 (rising_factorial_product k n : ℤ)}.Finite

def finite_n_where_binomial_is_power : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | k ≤ n ∧ squarefree_2 (n.choose k : ℤ)}.Finite

def abc_implies_omega_lower_bound_rising_factorial : Prop := three_ideal_height_bound → omega_lower_bound_rising_factorial

def abc_implies_log_omega_rising_factorial : Prop := three_ideal_height_bound → log_omega_lower_bound_rising_factorial

def abc_implies_finite_rising_factorial_powers : Prop := three_ideal_height_bound → finite_n_where_rising_factorial_is_power

def abc_implies_finite_binomial_powers : Prop := three_ideal_height_bound → finite_n_where_binomial_is_power

def finite_coincident_arithmetic_progression_prime_supports : Prop :=
  ∀ k : ℕ, 5 ≤ k → {q : (ℕ × ℕ) × (ℕ × ℕ) | 0 < q.1.1 ∧ 0 < q.1.2 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧
    q.1.1.Coprime q.1.2 ∧ q.2.1.Coprime q.2.2 ∧ q.1 ≠ q.2 ∧
    ∀ i < k, radical_diophantine_approximation_height_bounds (q.1.1 + i * q.1.2) = radical_diophantine_approximation_height_bounds (q.2.1 + i * q.2.2)}.Finite

def abc_implies_finite_coincident_ap_prime_supports : Prop := three_ideal_height_bound → finite_coincident_arithmetic_progression_prime_supports

def omega_lower_bound_polynomial_exponential_values : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ a : ℕ, 2 ≤ a → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval ((a : ℤ) ^ n) ≠ 0 →
      c * (a : ℝ) ^ ((n : ℝ) * ((f.natDegree : ℝ) - ε)) ≤ (radical_diophantine_approximation_height_bounds (f.eval ((a : ℤ) ^ n)).natAbs : ℝ)

def omega_lower_bound_polynomial_factorial_values : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval (n.factorial : ℤ) ≠ 0 →
      c * (n.factorial : ℝ) ^ ((f.natDegree : ℝ) - ε) ≤ (radical_diophantine_approximation_height_bounds (f.eval (n.factorial : ℤ)).natAbs : ℝ)

def finite_smooth_values_of_polynomial : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ S : Finset ℕ,
    {x : ℤ | f.eval x ≠ 0 ∧ ∀ p ∈ (f.eval x).natAbs.primeFactors, p ∈ S}.Finite

def abc_implies_omega_lower_bound_polynomial_exponential : Prop := three_ideal_height_bound → omega_lower_bound_polynomial_exponential_values

def three_ideal_height_implies_omega_lower_bound : Prop := three_ideal_height_bound → omega_lower_bound_polynomial_factorial_values

def three_ideal_height_implies_finite_smooth_values : Prop := three_ideal_height_bound → finite_smooth_values_of_polynomial

def elliptic_curve_height_bounds_2 : Prop :=
  ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ x y A B : ℤ, y ^ 2 = x ^ 3 + A * x + B → x * y * A * B ≠ 0 →
      MvPolynomial.eval ![y ^ 2, -x ^ 3, -(A * x), -B] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(A : ℝ)| ^ ((1 : ℝ) / 2)) (|(B : ℝ)| ^ ((1 : ℝ) / 3)) ^ (10 + ε)

def diophantine_approximation_implies_elliptic_height : Prop := diophantine_approximation_bound_diophantine_approximation_height_bounds → elliptic_curve_height_bounds_2

def linear_recurrence_height_conjecture (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α β a b : F, α ≠ 0 → β ≠ 0 → a ≠ 0 → b ≠ 0 → (∀ k : ℕ, 0 < k → (α / β) ^ k ≠ 1) →
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, a * α ^ n + b * β ^ n ≠ 0 →
      (1 - ε) * n * ht (α / β) - C ≤
        (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F α = 1 ∧ v.valuation F β = 1 ∧
          v.valuation F a = 1 ∧ v.valuation F b = 1 ∧ v.valuation F (a * α ^ n + b * β ^ n) < 1),
            log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def root_of_unity_valuation_infinite (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α : F, α ≠ 0 → (∀ k : ℕ, 0 < k → α ^ k ≠ 1) →
    {v : HeightOneSpectrum (𝓞 F) | ∃ n : ℕ, 0 < n ∧ v.valuation F (α ^ n - 1) = WithZero.exp (-1 : ℤ)}.Infinite

def linear_recurrence_sequence (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * linear_recurrence_sequence P Q (n + 1) - Q * linear_recurrence_sequence P Q n

def recurrence_square_finiteness : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → Q ≠ 0 → P ^ 2 ≠ 0 → P ^ 2 ≠ Q → P ^ 2 ≠ 2 * Q → P ^ 2 ≠ 3 * Q →
    P ^ 2 ≠ 4 * Q → {n : ℕ | squarefree_2 (linear_recurrence_sequence P Q n)}.Finite

def abc_implies_linear_recurrence_height : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], abc_conjecture_for_number_field F → linear_recurrence_height_conjecture F

def abc_implies_valuation_infinitude : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], abc_conjecture_for_number_field F → root_of_unity_valuation_infinite F

def uniform_bounded_height_implies_recurrence_square_finiteness : Prop := bounded_height_for_all_epsilon → recurrence_square_finiteness

def elliptic_log_height_bound : Prop :=
  ∃ C : ℝ, ∀ (k : ℤ) (S : Finset ℕ) (a b c : ℤ), k ≠ 0 → (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 6 ∣ k) →
    (∀ p ∈ S, p.Prime) → 0 < b → IsCoprime a b → (∀ p ∈ b.natAbs.primeFactors, p ∈ S) →
      c ^ 2 = a ^ 3 + k * b ^ 6 →
        log (max |(a : ℝ)| ((b : ℝ) ^ 2)) ≤ C * (log (radical_diophantine_approximation_height_bounds k.natAbs) + ∑ p ∈ S, log (p : ℝ) + 1)

def strong_abc_radical_implies_elliptic_log_bound : Prop := strong_abc_with_radical → elliptic_log_height_bound

end valuation_height_bounds_4
