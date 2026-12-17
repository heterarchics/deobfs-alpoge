module
public import Proofs.valuation_heights_kahler

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

section Defs
variable {F : Type} [Field F] [NumberField F]

def integral_point_condition_integral_point_heights (a b c x : F) : Prop := ∀ (w : FinitePlace F) (u : F), w 6 = 1 → w c = 1 → w (u ^ 4 * a) ≤ 1 →
  w (u ^ 6 * b) ≤ 1 → w (u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 → w (u ^ 2 * x) ≤ 1

def elliptic_curve_integral_points (a b c : F) : Set (F × F) := {p | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ integral_point_condition_integral_point_heights a b c p.1}

def normalized_log_height_integral_point_heights (a b x : F) : ℝ := logHeight ![x ^ 6, a ^ 3, b ^ 2] / (12 * finrank ℚ F)

def homogeneous_form_eval_integral_point_heights {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)

def squarefree_degree_n_or_n_minus_one {k : Type} [Field k] (n : ℕ) (φ : k[X]) : Prop :=
  Squarefree φ ∧ (φ.natDegree = n ∨ φ.natDegree + 1 = n)
end Defs

def bounded_rational_points_conductor_condition : Prop := ∃ N : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def uniform_bound_integral_points : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : F), c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (elliptic_curve_integral_points a b c).encard ≤ N

def scaling_height_bound_integral_point_heights_3 : Prop := ∃ N : ℕ, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b c : F, c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → N < (elliptic_curve_integral_points a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + C * (1 + Real.log |(discr F : ℝ)|)

def uniform_bound_fixed_c : Prop := ∀ d c : ℕ, c ≠ 0 → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (elliptic_curve_integral_points a b (c : F)).encard ≤ N

def bounded_coprime_representations : Prop := ∀ n, 3 ≤ n → ∃ N C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → C * H ^ C < |m| →
    {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def bounded_coprime_representations_unconditional : Prop := ∀ n, 3 ≤ n → ∀ φ : ℤ[X], squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ)) → ∃ N : ℕ,
  ∀ m : ℤ, {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def bounded_representations_number_field : Prop := ∀ n, 4 ≤ n → ∀ d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (φ : F[X]) (m : F), squarefree_degree_n_or_n_minus_one n φ → m ≠ 0 → {p : F × F | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m}.encard ≤ N

def main_theorem : Prop :=
  ((height_upper_bound_property_diophantine_approximation_framework_2 {1} fun C L => C * (1 + L)) → bounded_rational_points_conductor_condition ∧ bounded_coprime_representations ∧ bounded_coprime_representations_unconditional) ∧
  ((∀ d, height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => C * (1 + L)) → uniform_bound_integral_points) ∧
  ((height_upper_bound_property_diophantine_approximation_framework_2 Set.univ fun C L => C * (1 + L)) → scaling_height_bound_integral_point_heights_3) ∧
  ((∀ d, height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => L + C) → uniform_bound_fixed_c) ∧ (bounded_rational_points_on_curves → bounded_representations_number_field)

def existence_of_derivation_extension : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (φ : k[X]) (m : k), 0 < n → m ≠ 0 →
  Squarefree φ → 0 < φ.natDegree → ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K) (D : Derivation k K K),
    transcendental_extension_with_trivial_residues_heights_valuations_kahler k K ∧ entropy_axioms_full (C (C m) * X ^ n - C φ) t y ∧ D t = 1

def hahn_order_valuation_subrings : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (φ : k[X]) (m : k)
  (t y : K), 4 ≤ n → m ≠ 0 → squarefree_degree_n_or_n_minus_one n φ → transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → entropy_axioms_full (C (C m) * X ^ n - C φ) t y →
    2 ≤ kaehler_differential_rank k K

def valuation_bounds_on_elliptic_points : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → x ≠ 0 → y ≠ 0 → 3 * x ^ 2 + a ≠ 0 →
    (∀ μ : ℝ, w (y / x) ≤ μ → w ((3 * x ^ 2 + a) / 2 / y) ≤ μ → w (3 * x * y / ((3 * x ^ 2 + a) / 2)) ≤ μ →
      absolute_value_bound_heights_valuations_kahler w 1 (3 * x) (μ ^ 2) ∧ absolute_value_bound_heights_valuations_kahler w 3 (3 * a) (μ ^ 4) ∧ absolute_value_bound_heights_valuations_kahler w 13 (27 * b) (μ ^ 6)) ∧
    (IsNonarchimedean w → w 6 = 1 → w a ≤ 1 → w b ≤ 1 → w x ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      (w y = 1 ∧ (w x = 1 ∨ w (x + 1) = 1)) ∨ (w ((3 * x ^ 2 + a) / 2) = 1 ∧ w (y + 1) = 1))

def height_properties_and_invariance : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    0 ≤ normalized_log_height_integral_point_heights a b x ∧ ht x + ht y ≤ C * (1 + ht a + ht b + normalized_log_height_integral_point_heights a b x) ∧
    (∀ u : F, u ≠ 0 → normalized_log_height_integral_point_heights (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = normalized_log_height_integral_point_heights a b x) ∧
    ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + normalized_log_height_integral_point_heights a b x) ∧
    ∀ (E : Type) [Field E] [NumberField E] (f : F →+* E), normalized_log_height_integral_point_heights (f a) (f b) (f x) = normalized_log_height_integral_point_heights a b x

def mordell_equation_integral_points_approximation (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), finrank ℚ F = d → c ≠ 0 →
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) → N < T.encard →
      ∃ p ∈ T, normalized_log_height_integral_point_heights a b p.1 ≤ η * (ht a + ht b + ht c + max 0 (err C (Real.log |(discr F : ℝ)|))) + N

def resultant_bound_for_coprime_solutions_integral_point_heights_3 : Prop := ∀ n, 3 ≤ n → ∃ C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ), squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ)) →
  (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ C * H ^ C ∧ ∀ x y : ℤ,
    (IsCoprime x y → ∀ q : ℤ, q ∣ homogeneous_form_eval_integral_point_heights (n - 1) φ.derivative x y →
      q ∣ homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ C * H ^ C *
      max |homogeneous_form_eval_integral_point_heights (n - 1) φ.derivative x y| |homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * φ.derivative) x y|

def height_bound_for_fixed_value_solutions : Prop := ∀ n, 3 ≤ n → ∀ r : ℕ, ∃ N : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → N < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ N * H ^ N * |m|

def main_implication_chain_1_integral_point_heights_3 : Prop := basis_with_valuation_existence → basis_properties_conjecture → kaehler_trace_equivalence_heights_valuations_kahler → hahn_order_valuation_subrings
def approximation_property_from_hypotheses : Prop := bounded_solution_set → existence_of_derivation_extension → derivation_prolongation_exists → specialization_many_roots → height_bound_algebraic_independence.adjoin_height_bound → valuation_bounds_on_elliptic_points →
  height_properties_and_invariance → ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → tower_data_probabilistic_independence_bounds 𝒟 err → mordell_equation_integral_points_approximation 𝒟 err
def bounded_integral_points_for_fixed_degree : Prop := height_properties_and_invariance → number_field_height_lemmas_height_bound_conjecture_chain_3 → ∀ d, (mordell_equation_integral_points_approximation {d} fun C L => C * (1 + L)) →
  ∀ (F : Type) [Field F] [NumberField F] (c : F), finrank ℚ F = d → c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (elliptic_curve_integral_points a b c).encard ≤ N
def rational_integral_points_finiteness : Prop :=
  (∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (elliptic_curve_integral_points a b 1).encard ≤ N) → bounded_rational_points_conductor_condition
def universal_approximation_implies_property : Prop := height_properties_and_invariance → (mordell_equation_integral_points_approximation Set.univ fun C L => C * (1 + L)) → scaling_height_bound_integral_point_heights_3
def degreewise_approximation_implies_property : Prop := height_properties_and_invariance → number_field_height_lemmas_height_bound_conjecture_chain_3 → (∀ d, mordell_equation_integral_points_approximation {d} fun C L => L + C) → uniform_bound_fixed_c
def height_bound_from_hypotheses_integral_point_heights : Prop := bounded_solution_set → existence_of_derivation_extension → derivation_prolongation_exists → specialization_many_roots → height_bound_algebraic_independence.adjoin_height_bound → resultant_bound_for_coprime_solutions_integral_point_heights_3 →
  (tower_data_probabilistic_independence_bounds {1} fun C L => C * (1 + L)) → height_bound_for_fixed_value_solutions
def height_bound_implies_two_properties : Prop := height_bound_for_fixed_value_solutions → bounded_coprime_representations ∧ bounded_coprime_representations_unconditional
def implication_chain_2_integral_point_heights : Prop := existence_of_derivation_extension → hahn_order_valuation_subrings → bounded_rational_points_on_curves → bounded_representations_number_field

end valuation_height_bounds_4.Integral
