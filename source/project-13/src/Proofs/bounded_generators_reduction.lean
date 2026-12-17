import Proofs.minkowski_reduced_basis

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

section approximation_condition_weighted_triple_approximation
variable (F : Type) [Field F] [NumberField F]
def bit_decode : ℕ := Nat.clog 2 (finrank ℚ F) + 2
def log_three_times_bound_plus_house : ℝ := Real.log (3 * approximation_constant F) + normalized_log_discriminant_algebraic_number_theory_minkowski F
end approximation_condition_weighted_triple_approximation

def tensor_table_evaluate {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R :=
  ∑ J, (c J : R) * subset_product_x s ∅ J

structure bounded_lift_and_approximation {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) :
    Prop where
  lift : ∀ x : 𝓞 F, ∃ c, tensor_table_evaluate s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  of_target : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J,
      (x J : ℂ) * subset_product_x (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, tensor_table_evaluate s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ

def existence_bounded_generators : Prop := ∀ (F : Type) [Field F] [NumberField F],
    ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * bit_decode F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * bit_decode F * log_three_times_bound_plus_house F)) ∧
  bounded_lift_and_approximation s (10 ^ 5 * bit_decode F ^ 2 * log_three_times_bound_plus_house F)

def matrix_weighted_combination {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R)
    (g : Matrix (small_finset m r) (small_finset m r) R) (I : small_finset m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * subset_product_x s I'.1 J

def mv_poly_weight_bounded {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop :=
  ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B

structure reduction_data_structure_algebraic_number_theory_minkowski {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ)
    (ℓ H E : ℝ) where
  g : Matrix (small_finset m r) (small_finset m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : small_finset m r → ℕ
  rank_inj : Function.Injective rank
  step : small_finset m r → 𝓞 F
  frame_rank_distinctness : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : small_finset m r → ℝ
  wt_le_card_weight_encoding_bounds : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, tensor_table_evaluate s c = 0 ∧ matrix_weighted_combination s g I c = N * step I ∧
      (∀ I', rank I < rank I' → matrix_weighted_combination s g I' c = 0) ∧
    mv_poly_weight_bounded ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E

structure main_construction_structure_algebraic_number_theory_minkowski (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * bit_decode F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  house_bounded_by_infinite_places_place_valuation_product_bounds : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, tensor_table_evaluate s c = x ∧ mv_poly_weight_bounded ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → reduction_data_structure_algebraic_number_theory_minkowski s m ℓ H (n ^ 5 * log_three_times_bound_plus_house F + T)

def threshold_T (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * bit_decode F ^ 2 * (log_three_times_bound_plus_house F + Real.log (K + 1))
def threshold_H (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * bit_decode F) ^ (n + 3)

def main_existence_statement_algebraic_number_theory_minkowski_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (main_construction_structure_algebraic_number_theory_minkowski F n K (threshold_T F n K) (threshold_H F n))

end bounded_height_framework.algebraic_number_theory_minkowski
