import Proofs.different_kahler_approximation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

section approximation_condition_weighted_triple_approximation
variable (F : Type) [Field F] [NumberField F]
def bit_decode : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def log_three_times_bound_plus_house : ℝ := Real.log (3 * approximation_constant F) + normalized_log_discriminant_algebraic_number_theory_minkowski F
end approximation_condition_weighted_triple_approximation

def gen_element_of_index_schanuel_main_existence {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R := ∑ J, (c J : R) * subset_product_2 s ∅ J

structure integral_basis_property_algebraic_number_theory_minkowski {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) : Prop where
  lift : ∀ x : 𝓞 F, ∃ c, gen_element_of_index_schanuel_main_existence s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  of_target : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * subset_product_2 (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, gen_element_of_index_schanuel_main_existence s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def exists_small_generators_with_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * bit_decode F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * bit_decode F * log_three_times_bound_plus_house F)) ∧
  integral_basis_property_algebraic_number_theory_minkowski s (10 ^ 5 * bit_decode F ^ 2 * log_three_times_bound_plus_house F)

def matrix_coefficient_sum {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R) (g : Matrix (small_finset m r) (small_finset m r) R) (I : small_finset m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * subset_product_2 s I'.1 J

def weighted_degree_bounded {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop := ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure adapted_matrix_structure {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ) (ℓ H T : ℝ) where
  g : Matrix (small_finset m r) (small_finset m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card = I.1.card
  rank : small_finset m r → ℕ
  rank_inj : Function.Injective rank
  cut : ℕ
  shift : ∀ I, ∃ c, (rank I < cut → gen_element_of_index_schanuel_main_existence s c = 0) ∧ matrix_coefficient_sum s g I c = 1 ∧ (∀ I', rank I < rank I' → matrix_coefficient_sum s g I' c = 0) ∧
    ∀ J, |c J| ≤ if J.card = I.1.card then 1 else 0
  flat : ∀ x : 𝓞 F, approximation_by_surjective_eval m x → ∃ c, gen_element_of_index_schanuel_main_existence s c = x ∧ (∀ I, cut ≤ rank I → matrix_coefficient_sum s g I c = 0) ∧
    weighted_degree_bounded ℓ c (Real.exp T * house (x : F) + Real.exp H)

structure flag_structure_algebraic_number_theory_minkowski_3 (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * bit_decode F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  house_bound_by_infinite_places_place_valuation_product_bounds : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  flag : ∀ m, m < n → adapted_matrix_structure s (m + 1) ℓ H T

def threshold_T (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * bit_decode F ^ 2 * (log_three_times_bound_plus_house F + Real.log (K + 1))
def threshold_H (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * bit_decode F) ^ (n + 3)

def main_existence_statement_algebraic_number_theory_minkowski_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (flag_structure_algebraic_number_theory_minkowski_3 F n K (threshold_T F n K) (threshold_H F n))

end bounded_height_framework.algebraic_number_theory_minkowski
