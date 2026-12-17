module
public import Proofs.diophantine_height_bounds_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_squarefree_roots
open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

section
variable {F : Type} [Field F] [NumberField F]

def sum_nat_abs_coeffs_height_bounds_transfer (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def normalized_log_discriminant_height_bound_squarefree_roots : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def good_function_structure_probabilistic_independence_bounds {ι : Type} (b : ι → F) (v : HeightOneSpectrum (𝓞 F)) : Prop := ∀ i, v.valuation F (b i) = 1

def bad_valuation_sum {ι : Type} (b : ι → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ good_function_structure_probabilistic_independence_bounds b v), Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def local_nth_power_condition {ι κ : Type} (b : ι → F) (n : ℕ) (α : κ → F) (x : F) : Prop :=
  ∀ v, good_function_structure_probabilistic_independence_bounds b v → v.valuation F 6 = 1 ∧ (∀ i j, i ≠ j → v.valuation F (α i - α j) = 1) ∧
    ∀ i, v.valuation F (x - α i) < 1 → ∃ w : F, v.valuation F (x - α i) = v.valuation F w ^ n
end

def main_multivariable_approximation (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def height_bound_for_roots (m d : ℕ) (C : ℝ) : Prop := ∀ N, main_multivariable_approximation N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f → f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * normalized_log_discriminant_height_bound_squarefree_roots F + 200 * m ^ 2 * (sum_nat_abs_coeffs_height_bounds_transfer f + 1) + C

def independent_pair_structure : Prop := ∀ m d, ∃ C, height_bound_for_roots m d C
def computable_bound_exists_height_bound_squarefree_roots : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ m d, height_bound_for_roots m d (C m d)

def uniform_approximation_bound_height_bound_squarefree_roots (D : ℕ) (ε C : ℝ) : Prop := 0 ≤ ε ∧ 0 ≤ C ∧ ∀ d ≤ D, height_bound_property_diophantine_approximation_height_bounds d ε C

def height_bound_degree_five : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 5 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → local_nth_power_condition b 2 α x → uniform_approximation_bound_height_bound_squarefree_roots (16 * finrank ℚ F) ε C →
    (1 - 3 * ε) * ht x ≤ 16 * (1 + ε) * (bad_valuation_sum b + normalized_log_discriminant_height_bound_squarefree_roots F + 3) + 16 * C + 3 * ∑ i, ht (α i) + 10

def height_bound_degree_four : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 4 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → local_nth_power_condition b 3 α x → uniform_approximation_bound_height_bound_squarefree_roots (54 * finrank ℚ F) ε C →
    (2 - ε) * ht x ≤ 9 * (1 + ε) * (bad_valuation_sum b + normalized_log_discriminant_height_bound_squarefree_roots F + 5) + 9 * C + 6 * ∑ i, ht (α i) + 30

def height_bound_general_degree : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 3 → F) (x : F)
  (n : ℕ) (ε C : ℝ), 0 < n → (∀ i, b i ≠ 0) → Function.Injective α → local_nth_power_condition b n α x →
    uniform_approximation_bound_height_bound_squarefree_roots (finrank ℚ F) ε C →
    (1 - 3 * (1 + ε) / n) * ht x ≤ (1 + ε) * (bad_valuation_sum b + normalized_log_discriminant_height_bound_squarefree_roots F + 1) + C + 3 * ∑ i, ht (α i) + 10

def approximation_implies_bound : Prop := ∀ (m d : ℕ) (C : ℝ), uniform_approximation_bound_height_bound_squarefree_roots (54 * m.factorial * d) (1 / 67) C → height_bound_for_roots m d (17 * C)

def good_curve_structure : Prop :=
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F),
    ht (algebraMap F L x) = ht x) ∧
  ∀ (F : Type) [Field F] [NumberField F] (x y : F) (n : ℕ), 0 ≤ ht x ∧ ht x⁻¹ = ht x ∧ ht (-x) = ht x ∧
    ht (x ^ n) = n * ht x ∧ ht (x * y) ≤ ht x + ht y ∧ ht (x + y) ≤ ht x + ht y + Real.log 2 ∧ ht (n : F) = Real.log n

def different_valuation_bound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (θ : L)
  (G : F[X]) (P : HeightOneSpectrum (𝓞 L)), IntermediateField.adjoin F {θ} = ⊤ → G.Monic → aeval θ G = 0 →
    (∀ i, P.valuation L (algebraMap F L (G.coeff i)) ≤ 1) →
    ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), P.valuation L (δ : L) = P.valuation L (aeval θ (derivative G))

def conductor_discriminant_bound_height_bound_squarefree_roots : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (k : HeightOneSpectrum (𝓞 L) →₀ ℤ),
    (∀ P, ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), WithZero.exp (-k P) ≤ P.valuation L (δ : L)) →
    normalized_log_discriminant_height_bound_squarefree_roots L ≤ normalized_log_discriminant_height_bound_squarefree_roots F + (k.sum fun P j => j * Real.log (Ideal.absNorm P.asIdeal)) / finrank ℚ L

def root_adjoin_height_bound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [Finite ι]
  (b : ι → F) (n : ℕ) (z : F) (β : L), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → z ≠ 0 → β ^ n = algebraMap F L z →
    IntermediateField.adjoin F {β} = ⊤ → (∀ v, good_function_structure_probabilistic_independence_bounds b v → ∃ w : F, v.valuation F z = v.valuation F w ^ n) →
    bad_valuation_sum (algebraMap F L ∘ b) + normalized_log_discriminant_height_bound_squarefree_roots L ≤ bad_valuation_sum b + normalized_log_discriminant_height_bound_squarefree_roots F + Real.log n
def main_implication_chain_height_bound_squarefree_roots_2 : Prop := different_valuation_bound → conductor_discriminant_bound_height_bound_squarefree_roots → root_adjoin_height_bound

def simultaneous_root_extension : Prop := ∀ (k : ℕ) (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (n : ℕ)
  (z : Fin k → F), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → (∀ j, z j ≠ 0) →
    (∀ j v, good_function_structure_probabilistic_independence_bounds b v → ∃ w : F, v.valuation F (z j) = v.valuation F w ^ n) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (r : Fin k → L),
      finrank ℚ L ≤ n ^ k * finrank ℚ F ∧ (∀ j, r j ^ n = algebraMap F L (z j)) ∧
      bad_valuation_sum (algebraMap F L ∘ b) + normalized_log_discriminant_height_bound_squarefree_roots L ≤ bad_valuation_sum b + normalized_log_discriminant_height_bound_squarefree_roots F + k * Real.log n
def single_to_multi_root_implication : Prop := root_adjoin_height_bound → simultaneous_root_extension

def relation_preserved_under_extension : Prop := ∀ (F L ι κ : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (b : ι → F) (n : ℕ) (α : κ → F) (x : F), local_nth_power_condition b n α x →
    local_nth_power_condition (algebraMap F L ∘ b) n (algebraMap F L ∘ α) (algebraMap F L x)

def germ_log_bound_nonvanishing {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (k : ℕ) (u : F) : Prop :=
  ∀ y, y = u ∨ y = u - 1 ∨ y = u⁻¹ → v y < 1 → v y ≤ WithZero.exp (-k : ℤ)

def height_bound_for_valuation_condition : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (k : ℕ) (u : F), 0 < k →
  (∀ i, b i ≠ 0) → u ≠ 0 → u ≠ 1 → (∀ v, good_function_structure_probabilistic_independence_bounds b v → germ_log_bound_nonvanishing (v.valuation F) k u) →
    normalized_varying_places_height u ≤ bad_valuation_sum b + (3 * ht u + Real.log 2) / k

def cross_ratio_is_unit_for_four_squares : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (r : Fin 4 → F),
  v 2 = 1 → (∀ i j, i ≠ j → v (r i ^ 2 - r j ^ 2) = 1) →
    germ_log_bound_nonvanishing v 4 ((r 0 - r 1) * (r 2 - r 3) / ((r 0 - r 2) * (r 1 - r 3)))

def cube_root_cross_ratio_is_unit : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (ζ X Y Z : F),
  ζ ^ 2 + ζ + 1 = 0 → v 3 = 1 → v (X ^ 3 - Y ^ 3) = 1 → v (Y ^ 3 - Z ^ 3) = 1 → v (Z ^ 3 - X ^ 3) = 1 →
    germ_log_bound_nonvanishing v 9 (-((X - ζ * Y) * (ζ * Y - ζ ^ 2 * Z) * (ζ ^ 2 * Z - X)) / ((X - Y) * (Y - Z) * (Z - X)))

def main_theorem_case_4 : Prop := good_curve_structure → simultaneous_root_extension → relation_preserved_under_extension → height_bound_for_valuation_condition → cross_ratio_is_unit_for_four_squares → height_bound_degree_five
def main_theorem_case_9 : Prop := good_curve_structure → simultaneous_root_extension → relation_preserved_under_extension → height_bound_for_valuation_condition → cube_root_cross_ratio_is_unit → height_bound_degree_four
def auxiliary_implication_height_bound_squarefree_roots : Prop := good_curve_structure → height_bound_for_valuation_condition → height_bound_general_degree

def field_extension_height_bound_height_bound_squarefree_roots : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (f : F[X])
  (ρ : L), aeval ρ f = 0 → aeval ρ (derivative f) ≠ 0 → IntermediateField.adjoin F {ρ} = ⊤ →
    normalized_log_discriminant_height_bound_squarefree_roots L ≤ normalized_log_discriminant_height_bound_squarefree_roots F + f.natDegree * (sum_nat_abs_coeffs_height_bounds_transfer f + 2)
def splitting_field_height_implication : Prop := good_curve_structure → different_valuation_bound → conductor_discriminant_bound_height_bound_squarefree_roots → field_extension_height_bound_height_bound_squarefree_roots

def bounded_approximation_arrays : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), Squarefree f →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : Fin f.natDegree → L),
    finrank ℚ L ≤ f.natDegree.factorial * finrank ℚ F ∧ Function.Injective α ∧
    f.map (algebraMap F L) = C (algebraMap F L f.leadingCoeff) * ∏ i, (X - C (α i)) ∧
    (∀ i, ht (α i) ≤ sum_nat_abs_coeffs_height_bounds_transfer f + 1) ∧ normalized_log_discriminant_height_bound_squarefree_roots L ≤ normalized_log_discriminant_height_bound_squarefree_roots F + f.natDegree ^ 2 * (sum_nat_abs_coeffs_height_bounds_transfer f + 2)
def squarefree_splitting_implication : Prop := good_curve_structure → field_extension_height_bound_height_bound_squarefree_roots → bounded_approximation_arrays

def height_sum_bound_height_bound_squarefree_roots : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (b : ι → F), (∀ i, b i ≠ 0) →
  0 ≤ bad_valuation_sum b ∧ bad_valuation_sum b ≤ 2 * ∑ i, ht (b i)

def main_implication_chain_height_bound_squarefree_roots_3 : Prop := good_curve_structure → bounded_approximation_arrays → height_sum_bound_height_bound_squarefree_roots → height_bound_degree_five → height_bound_degree_four → height_bound_general_degree → approximation_implies_bound
def final_conditional_pair : Prop := approximation_implies_bound → (uniform_height_bound_exists_diophantine_approximation_height_bounds → independent_pair_structure) ∧ (exists_computable_bound_diophantine_approximation_height_bounds → computable_bound_exists_height_bound_squarefree_roots)

end bounded_height_framework.height_bound_squarefree_roots
