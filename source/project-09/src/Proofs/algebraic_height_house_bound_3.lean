import Proofs.index_type_convenience

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def log_abs_norm_algebraic_height_and_house_bound {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def ideal_log_norm_sum {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def teichmuller_product {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
def complex_harmonic_transform (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2

def base_degree_bound_algebraic_height_and_house_bound (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
def extended_degree_bound (d r : ℕ) : ℕ := 100 * (base_degree_bound_algebraic_height_and_house_bound d + (d + 1) * r ^ 4)

def min_one_property_algebraic_height_and_house_bound_3 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ discr_log_bound_height_bound_monomial_system F

def height_axiom_system_algebraic_height_and_house_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  log_house (x * y) ≤ log_house x + log_house y ∧ log_house (x + y) ≤ max (log_house x) (log_house y) + 1 ∧ log_house (-x) = log_house x ∧ 0 ≤ log_house x ∧
  (y ≠ 0 → log_house x ≤ log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y) ∧
  (x ≠ 0 → 0 ≤ log_abs_norm_algebraic_height_and_house_bound x ∧ log_abs_norm_algebraic_height_and_house_bound x ≤ finrank ℚ F * log_house x) ∧ (x ≠ 0 → y ≠ 0 → log_abs_norm_algebraic_height_and_house_bound (x * y) = log_abs_norm_algebraic_height_and_house_bound x + log_abs_norm_algebraic_height_and_house_bound y) ∧
  ∀ n : ℤ, log_house (n : 𝓞 F) = negation_vector n ∧ log_abs_norm_algebraic_height_and_house_bound (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def minkowski_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (discr_log_bound_height_bound_monomial_system F) * t w

def height_log_norm_identity : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * diophantine_approximation_height_bounds.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    log_abs_norm_algebraic_height_and_house_bound c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def diophantine_approximation_existence_algebraic_height_and_house_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    log_house c ≤ diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F ∧ log_house a ≤ diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F + B ∧ log_house (c - a) ≤ diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F + B + 1 ∧
    finrank ℚ F * (diophantine_approximation_height_bounds.ht X - B) ≤ log_abs_norm_algebraic_height_and_house_bound c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F

def three_ideal_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  ideal_log_norm_sum (Ideal.span {a}) + ideal_log_norm_sum (Ideal.span {c - a}) + ideal_log_norm_sum (Ideal.span {c}) ≤
    finrank ℚ F * diophantine_approximation_height_bounds.normalized_varying_places_height ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)

def ideal_power_factorization_bound_algebraic_height_and_house_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - ideal_log_norm_sum I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def matrix_split_data : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → log_house (∏ j, u j ^ k j) ≤ log_house y + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F) ∧
    (1 - 2 / (r : ℝ)) * log_abs_norm_algebraic_height_and_house_bound y - ideal_log_norm_sum (Ideal.span {y}) ≤ log_abs_norm_algebraic_height_and_house_bound (∏ j, u j ^ (ex r j - 1))

def unit_multiple_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F ∧
    log_house (y * ζ ^ r) ≤ log_abs_norm_algebraic_height_and_house_bound y / finrank ℚ F + r * discr_log_bound_height_bound_monomial_system F ∧ log_house α ≤ log_house y / r + finrank ℚ F * discr_log_bound_height_bound_monomial_system F

def bezout_coefficient_bound_algebraic_height_and_house_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) * discr_log_bound_height_bound_monomial_system F ∧
    log_house s ≤ finrank ℚ F * log_house c + base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) * discr_log_bound_height_bound_monomial_system F

def good_curve_structure : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  diophantine_approximation_height_bounds.ht (y + 1) ≤ diophantine_approximation_height_bounds.ht y + Real.log 2 ∧ diophantine_approximation_height_bounds.ht (2 * y) ≤ diophantine_approximation_height_bounds.ht y + Real.log 2 ∧
  diophantine_approximation_height_bounds.ht y⁻¹ = diophantine_approximation_height_bounds.ht y ∧ diophantine_approximation_height_bounds.ht (y ^ 2) = 2 * diophantine_approximation_height_bounds.ht y ∧ diophantine_approximation_height_bounds.ht (-y) = diophantine_approximation_height_bounds.ht y

def mobius_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * diophantine_approximation_height_bounds.ht X - 5 ≤ diophantine_approximation_height_bounds.ht (teichmuller_product X) ∧ diophantine_approximation_height_bounds.ht (teichmuller_product X) ≤ 2 * diophantine_approximation_height_bounds.ht X + 5

def mobius_height_function_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  diophantine_approximation_height_bounds.normalized_varying_places_height (teichmuller_product X) ≤ diophantine_approximation_height_bounds.normalized_varying_places_height X + diophantine_approximation_height_bounds.ht X + 2

def iterate_escape_bound : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖complex_harmonic_transform^[i] z‖ →
  ‖complex_harmonic_transform^[j] z‖ ≤ (2 : ℝ) * 16 ^ d

def main_estimates_and_descent : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - δ) * diophantine_approximation_height_bounds.ht x → 5 ≤ diophantine_approximation_height_bounds.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    diophantine_approximation_height_bounds.ht x ≤ diophantine_approximation_height_bounds.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * diophantine_approximation_height_bounds.ht X - (7 * finrank ℚ F + 5) ≤ diophantine_approximation_height_bounds.ht X - diophantine_approximation_height_bounds.normalized_varying_places_height X

def valuation_exponent_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * diophantine_approximation_height_bounds.ht X - (7 * finrank ℚ F + 5) ≤ diophantine_approximation_height_bounds.ht X - diophantine_approximation_height_bounds.normalized_varying_places_height X →
  (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht X →
  ∃ z : lt_2 r → 𝓞 F, solution_constraints (finrank ℚ F) r δ (diophantine_approximation_height_bounds.ht X) (extended_degree_bound (finrank ℚ F) r * discr_log_bound_height_bound_monomial_system F) z

def height_properties_imply_mobius_bound_algebraic_height_and_house_bound_3 : Prop := good_curve_structure → mobius_height_bound
def main_chain_implication_algebraic_height_and_house_bound : Prop := mobius_height_bound → mobius_height_function_bound → iterate_escape_bound → main_estimates_and_descent
def prop_chain_a_minkowski_to_diophantine : Prop := minkowski_existence → height_log_norm_identity → height_axiom_system_algebraic_height_and_house_bound → diophantine_approximation_existence_algebraic_height_and_house_bound
def prop_chain_b_ideal_factorization_to_span : Prop := ideal_power_factorization_bound_algebraic_height_and_house_bound → minkowski_existence → height_axiom_system_algebraic_height_and_house_bound → matrix_split_data
def prop_chain_c_minkowski_to_unit_multiple : Prop := minkowski_existence → height_axiom_system_algebraic_height_and_house_bound → unit_multiple_existence

end bounded_height_framework.F
