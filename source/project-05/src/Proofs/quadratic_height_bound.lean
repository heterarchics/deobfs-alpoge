module
public import Proofs.valuation_log_height

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.valuation_log_height_conjectures

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

def bilinear_eval_form {F : Type} [Field F] (A B : F[X]) (z w : F) : F := z * A.eval w + B.eval w

def linear_error_vojta_implication_chain : Prop := linear_error_vojta_conjecture → three_ideal_height_bound → complement_of_line_or_sphere_bounded

open scoped Classical in
def valuation_height_bound_statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F) (A B : F[X])
      (v : HeightOneSpectrum (𝓞 F)) (z : F),
    (∀ ρ ∈ orbit_union_finset τ p, v.valuation F ρ ≤ 1) →
    (∀ ρ ∈ orbit_union_finset τ p, ∀ ρ' ∈ orbit_union_finset τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) →
    (∀ k, v.valuation F (A.coeff k) ≤ 1) → (∀ k, v.valuation F (B.coeff k) ≤ 1) →
    (∀ i, bilinear_eval_form A B (p i) (τ (p i)) = 0) →
    (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) →
    z ∉ orbit_union_finset τ p → bilinear_eval_form A B z (τ z) ≠ 0 →
    (1 < v.valuation F z ∨ ∃ ρ ∈ orbit_union_finset τ p, v.valuation F (z - ρ) < 1) →
    (1 : ℝ) ≤ (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
      ((∑ i, (valuation_log_neg_valuation_log_height_conjectures v (z - p i) : ℝ)) + valuation_log_neg_valuation_log_height_conjectures v (bilinear_eval_form A B z (τ z))) / 2 +
      ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

open scoped Classical in
def quadratic_field_height_bound_statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ (M : ℕ) (p : Fin M → F) (A B : F[X]),
      (∀ i, bilinear_eval_form A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ orbit_union_finset τ p →
          bilinear_eval_form A B z (τ z) ≠ 0 →
          defect_sum (product_of_minimal_polynomials p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (bilinear_eval_form A B z (τ z))) / 2 +
              ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, ht (z - ρ) + C

def quadratic_field_height_bound_implication_chain : Prop :=
  valuation_height_bound_statement → height_bound_conjecture_valuation_log_height_conjectures_2 → finite_height_le_height → element_height_lower_bound → separable_polynomial_factorization_valuation_height_bounds_5 →
    quadratic_field_height_bound_statement

def polynomial_evaluation_height_bound_valuation_log_height_conjectures : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]) (n : ℕ), A.natDegree ≤ n →
    B.natDegree ≤ n → ∃ c : ℝ, ∀ z w : F, ht (bilinear_eval_form A B z w) ≤ ht z + n * ht w + c

open scoped Classical in
def bounded_height_on_t_set : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, square_norm_difference_property τ T →
      ∀ (M n : ℕ) (p : Fin M → F) (A B : F[X]), Function.Injective p → (∀ i, p i ∈ T) →
        n + 8 ≤ M → A.natDegree ≤ n → B.natDegree ≤ n →
          (∀ i, bilinear_eval_form A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z ∈ T,
            z ∉ orbit_union_finset τ p → bilinear_eval_form A B z (τ z) ≠ 0 → ht z ≤ C

def bounded_height_on_t_implication_chain : Prop :=
  quadratic_field_conjecture → quadratic_field_height_bound_statement → polynomial_evaluation_height_bound_valuation_log_height_conjectures → separable_polynomial_factorization_valuation_height_bounds_5 → height_galois_invariance →
    height_triangle_inequality_valuation_height_bounds_5_2 → height_nonnegativity_valuation_height_bounds_5 → bounded_height_on_t_set

def existence_of_nontrivial_polynomial_solution_valuation_log_height_conjectures_3 : Prop :=
  ∀ (K : Type) [Field K] (M n : ℕ) (weighted_finsupp_set : Fin M → K × K), M < 2 * (n + 1) →
    ∃ A B : K[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ n ∧ B.natDegree ≤ n ∧
      ∀ i, bilinear_eval_form A B (weighted_finsupp_set i).1 (weighted_finsupp_set i).2 = 0

def infinite_zero_set_for_coprime_polynomials : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, square_norm_difference_property τ T → T.Infinite →
      ∃ A B : F[X], A ≠ 0 ∧ IsCoprime A B ∧ {z ∈ T | bilinear_eval_form A B z (τ z) = 0}.Infinite

def infinite_zero_set_implication_chain : Prop :=
  existence_of_nontrivial_polynomial_solution_valuation_log_height_conjectures_3 → bounded_height_on_t_set → infinite_zero_set_for_coprime_polynomials

def bezout_degree_bound_valuation_log_height_conjectures : Prop :=
  ∀ (K : Type) [Field K] (A B : K[X]) (n : ℕ), IsCoprime A B → 1 ≤ n →
    max A.natDegree B.natDegree = n → ∃ u v : K[X], u * A + v * B = 1 ∧
      u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1

def height_ratio_bound_valuation_log_height_conjectures : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]), IsCoprime A B → ∃ c : ℝ, ∀ w : F,
    A.eval w ≠ 0 → (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + c

def bezout_implies_height_bound : Prop := bezout_degree_bound_valuation_log_height_conjectures → height_ratio_bound_valuation_log_height_conjectures

def coprime_infinite_solution_degree_one : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (A B : F[X]), A ≠ 0 →
    IsCoprime A B → {z ∈ T | bilinear_eval_form A B z (τ z) = 0}.Infinite →
      A.natDegree ≤ 1 ∧ B.natDegree ≤ 1

def height_bound_implies_degree_one : Prop := height_ratio_bound_valuation_log_height_conjectures → height_galois_invariance → coprime_infinite_solution_degree_one

def mobius_infinite_solution_structure : Prop :=
  ∀ (S : Set ℂ) (a b α β γ δ : ℂ), a ≠ 0 → (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) →
    {z ∈ S | α * (a * z + b) * starRingEnd ℂ (a * z + b) + β * (a * z + b) +
      γ * starRingEnd ℂ (a * z + b) + δ = 0}.Infinite →
      (∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧ (S ∩ real_line_in_complex a' b' c').Infinite) ∨
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def special_set_infinite_structure : Prop :=
  ∀ S : Set ℂ, pairwise_rational_distance S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ real_line_in_complex a b c).Infinite) ∨
      ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def chain_to_special_set_structure : Prop :=
  complex_set_dichotomy → infinite_zero_set_for_coprime_polynomials → coprime_infinite_solution_degree_one → mobius_infinite_solution_structure →
    special_set_infinite_structure

def special_set_implies_final : Prop := special_set_infinite_structure → infinite_set_contains_line_or_sphere

end valuation_height_bounds_4.valuation_log_height_conjectures
