module
public import Proofs.abc_bounded_height_conjecture
public import Proofs.vojta_inequality_conjecture
public import Proofs.root_density_singular_series

@[expose] public section

namespace valuation_height_bounds_4.squarefree_value_density

open diophantine_approximation_height_bounds Real Filter Topology Polynomial

def squarefree_value_upper_bound_statement : Prop :=
  ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * homogenized_polynomial_value f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ H ^ A * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ)

open Classical in
noncomputable def count_squarefree_values (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card

def squarefree_count_asymptotic : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    |(count_squarefree_values f X : ℝ) - singular_series_univariate f 2 * X| ≤ C * (X : ℝ) ^ (1 - η)

def no_square_prime_divisor (f : ℤ[X]) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)

def infinitely_many_squarefree_prime_values : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → no_square_prime_divisor f →
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def bound_implies_squarefree_value_density_2 : Prop := squarefree_value_upper_bound_statement → three_ideal_height_bound

def bound_implies_asymptotic : Prop := squarefree_value_upper_bound_statement → squarefree_count_asymptotic

def bound_implies_infinite_squarefree_primes : Prop := squarefree_value_upper_bound_statement → infinitely_many_squarefree_prime_values

def has_large_squarefree_divisor (f : ℤ[X]) (X : ℝ) (m : ℤ) : Prop :=
  ∃ d : ℕ, Squarefree d ∧ X ^ (1 / 2 : ℝ) < d ∧ (d : ℤ) ^ 2 ∣ f.eval m

def no_three_large_divisors : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ (l : ℕ) (X₀ : ℝ),
    ∀ X : ℝ, X₀ ≤ X → ∀ m₁ m₂ m₃ : ℤ, X ≤ m₁ → m₁ + l < m₂ → m₂ + l < m₃ → (m₃ : ℝ) ≤ 2 * X →
      ((m₃ - m₁ : ℤ) : ℝ) ≤ X ^ η →
        ¬ (has_large_squarefree_divisor f X m₁ ∧ has_large_squarefree_divisor f X m₂ ∧ has_large_squarefree_divisor f X m₃)

def bound_implies_no_three_divisors : Prop := squarefree_value_upper_bound_statement → no_three_large_divisors

open Classical in
noncomputable def count_large_squarefree_divisors (f : ℤ[X]) (X : ℝ) : ℕ :=
  ((Finset.Icc ⌈X⌉ ⌊2 * X⌋).filter fun m : ℤ => has_large_squarefree_divisor f X m).card

def separable_poly_real_root_count_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    (count_large_squarefree_divisors f X : ℝ) ≤ C * X ^ (1 - η)

def implies_real_root_count_bound : Prop := no_three_large_divisors → separable_poly_real_root_count_bound

open Classical in
noncomputable def count_large_square_divisor (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => has_large_squarefree_divisor f X m).card

def separable_poly_mod_p_root_count_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    (count_large_square_divisor f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

def real_implies_mod_p_root_bound : Prop := separable_poly_real_root_count_bound → separable_poly_mod_p_root_count_bound

def squarefree_root_count_subpolynomial_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ d : ℕ, Squarefree d →
    (count_roots_mod_q f (d ^ 2) : ℝ) ≤ C * (d : ℝ) ^ ε

open Classical in
def root_count_mod_q_error_bound : Prop :=
  ∀ (f : ℤ[X]) (q X : ℕ), 1 ≤ q →
    |(((Finset.Icc 1 X).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card : ℝ) -
        (count_roots_mod_q f q : ℝ) * X / q| ≤ count_roots_mod_q f q

def moebius_sum_root_count_convergence : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * count_roots_mod_q f (d ^ 2) / (d : ℝ) ^ 2 -
        singular_series_univariate f 2| ≤ C * (Y : ℝ) ^ (-(1 / 2 : ℝ))

def height_bounded_factor : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε

def main_theorem_conditional_squarefree_value_density_2 : Prop :=
  squarefree_root_count_subpolynomial_bound → root_count_mod_q_error_bound → separable_poly_mod_p_root_count_bound → moebius_sum_root_count_convergence → height_bounded_factor →
    squarefree_count_asymptotic

open Classical in
def prime_sum_log_arithmetic_progression_mod_square : Prop :=
  ∀ l : ℕ, l.Prime → ∀ a : ℤ, IsCoprime a l → ∀ X : ℕ, 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD (l : ℤ) ^ 2]),
        Real.log p ≤ ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (Real.log ((l : ℝ) ^ 2) + 5) + Real.log X

open Classical in
def prime_sum_log_large_moduli_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z X : ℕ, 2 ≤ z → 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p : ℕ => p.Prime ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ l ^ 2 ≤ X ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)),
      Real.log p ≤ C * ((X : ℝ) * Real.log z / z + Real.sqrt X * Real.log X + 1)

def arithmetic_progression_implies_large_moduli_bound : Prop := prime_sum_log_arithmetic_progression_mod_square → prime_sum_log_large_moduli_bound

open Classical in
noncomputable def prime_dirichlet_series_restricted (S : ℕ → Prop) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ S p then Real.log p / (p : ℝ) ^ s else 0

def restricted_prime_series_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z : ℕ, 2 ≤ z → ∃ C' : ℝ,
    ∀ s : ℝ, 1 < s → s ≤ 2 →
      prime_dirichlet_series_restricted (fun p => ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)) s ≤
        C * (Real.log z / z) / (s - 1) + C'

def large_moduli_and_root_bound_implies_series_bound : Prop := prime_sum_log_large_moduli_bound → separable_poly_mod_p_root_count_bound → restricted_prime_series_bound

open Classical in
def squarefree_values_density_lower_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → no_square_prime_divisor f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, c₀ * (Nat.totient (product_prime_powers_upto_z 2 z) : ℝ) ≤
      (((Finset.range (product_prime_powers_upto_z 2 z)).filter fun a : ℕ => a.Coprime (product_prime_powers_upto_z 2 z) ∧
        ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (a : ℤ))).card : ℝ)

def squarefree_values_counting_function_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → no_square_prime_divisor f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      c₀ / (s - 1) - C ≤
        prime_dirichlet_series_restricted (fun p => ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (p : ℤ))) s

def density_implies_counting_bound : Prop := squarefree_values_density_lower_bound → squarefree_values_counting_function_bound

def counting_bound_implies_quadratic : Prop :=
  restricted_prime_series_bound → squarefree_values_counting_function_bound → infinitely_many_squarefree_prime_values

theorem main_theorem_squarefree_value_density_2 (hC : bound_implies_no_three_divisors)
    (hD : implies_real_root_count_bound) (hL : real_implies_mod_p_root_bound) (hR : squarefree_root_count_subpolynomial_bound)
    (hK : root_count_mod_q_error_bound) (hP : moebius_sum_root_count_convergence) (hT : height_bounded_factor)
    (hA : main_theorem_conditional_squarefree_value_density_2) : bound_implies_asymptotic :=
  fun hM => hA hR hK (hL (hD (hC hM))) hP hT

theorem main_theorem_with_density (hC : bound_implies_no_three_divisors)
    (hD : implies_real_root_count_bound) (hL : real_implies_mod_p_root_bound) (h_module_ext : prime_sum_log_arithmetic_progression_mod_square)
    (h_card_bound_6 : arithmetic_progression_implies_large_moduli_bound) (hB : large_moduli_and_root_bound_implies_series_bound) (hS : squarefree_values_density_lower_bound)
    (normalized_cross_term : density_implies_counting_bound) (hF : counting_bound_implies_quadratic) :
    bound_implies_infinite_squarefree_primes :=
  fun hM => hF (hB (h_card_bound_6 h_module_ext) (hL (hD (hC hM)))) (normalized_cross_term hS)

end valuation_height_bounds_4.squarefree_value_density
