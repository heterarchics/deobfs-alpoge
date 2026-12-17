module
public import Proofs.wronskian_bracket_expansion

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

def omega_table_vanishing_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (v : Fin (𝓑.m + 1) → K),
    (∀ l l', v l * 𝓑.ω l' + 𝓑.ω l * v l' = ∑ a, aeval 𝓑.t (𝓑.table l l' a) * v a) → v = 0

def dual_basis_determinant_inversion_heights_valuations_kahler_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K),
  (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 ∧ ∀ l',
    aeval 𝓑.t (Matrix.of fun l l' => 𝓑.table l l' 0).det * 𝓑.dual l' =
      ∑ c, aeval 𝓑.t (C ((𝓑.m + 1 : k)⁻¹) * (Matrix.of fun l l' => 𝓑.table l l' 0).adjugate c l') * 𝓑.ω c

def matrix_det_adjugate_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r e : ℕ) (A : Matrix (Fin r) (Fin r) F[X])
  (H : ℝ), 0 ≤ H → (∀ i j, (A i j).natDegree ≤ e) → (∀ i j n, ht ((A i j).coeff n) ≤ H) →
    A.det.natDegree ≤ r * e ∧ (∀ n, ht (A.det.coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)) ∧
      ∀ i j, (A.adjugate i j).natDegree ≤ r * e ∧ ∀ n, ht ((A.adjugate i j).coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)

def polynomial_product_height_bound_heights_valuations_kahler_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p p' : F[X]) (e e' : ℕ) (H H' : ℝ), 0 ≤ H →
  0 ≤ H' → p.natDegree ≤ e → p'.natDegree ≤ e' → (∀ n, ht (p.coeff n) ≤ H) → (∀ n, ht (p'.coeff n) ≤ H') →
    ∀ n, ht ((p * p').coeff n) ≤ (e + e' + 2) ^ 2 * (1 + H + H')

def degree_height_exponent (n : ℕ) : ℕ := (n + 2) ^ 12

def basis_determinant_relation : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ degree_height_exponent n ∧ (∀ j, ht (q.coeff j) ≤ degree_height_exponent n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ degree_height_exponent n ∧ ∀ j, ht ((c l b).coeff j) ≤ degree_height_exponent n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.D (𝓑.ω l) = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def basis_dual_relation : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ degree_height_exponent n ∧ (∀ j, ht (q.coeff j) ≤ degree_height_exponent n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ degree_height_exponent n ∧ ∀ j, ht ((c l b).coeff j) ≤ degree_height_exponent n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.dual l = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def main_implication_determinant : Prop := omega_table_vanishing_condition → matrix_det_adjugate_height_bound → basis_determinant_relation

def main_implication_dual : Prop := dual_basis_determinant_inversion_heights_valuations_kahler_2 → matrix_det_adjugate_height_bound → basis_dual_relation

def basis_inversion_property : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K),
  ∃ (h_frobenius_limit : witt_polynomial_data k K) (e : Fin (h_frobenius_limit.m + 1) ≃ Fin (𝓑.m + 1)), h_frobenius_limit.t = 𝓑.t⁻¹ ∧
    (∀ l, h_frobenius_limit.ω l = 𝓑.ω (e l) / 𝓑.t ^ 𝓑.d (e l)) ∧ (∀ l, h_frobenius_limit.d l = 𝓑.d (e l)) ∧
    (∀ f, h_frobenius_limit.D f = -(𝓑.t ^ 2 * 𝓑.D f)) ∧ (∀ l, h_frobenius_limit.dual l = 𝓑.t ^ 𝓑.d (e l) * 𝓑.dual (e l)) ∧
    ∀ l l' a j, ∃ j', (h_frobenius_limit.table l l' a).coeff j = (𝓑.table (e l) (e l') (e a)).coeff j'

def main_theorem_hypotheses_heights_valuations_kahler : Prop := omega_table_vanishing_condition → dual_basis_determinant_inversion_heights_valuations_kahler_2 → matrix_det_adjugate_height_bound →
  polynomial_product_height_bound_heights_valuations_kahler_2 → main_implication_determinant → main_implication_dual → basis_inversion_property → triple_iteration_auxiliary

end valuation_height_bounds_4.heights_valuations_kahler
