import Proofs.minkowski_constraint_system
import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
open NumberField Module MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def minkowski_log_constant (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * approximation_constant F)

def height_bound_expression_diophantine_approximation_minkowski (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F

def eval_mv_poly_at_z {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (shifted_polynomial_algebraic_number_theory_minkowski j G)

def minkowski_hypotheses : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F ∧ 2 ≤ approximation_constant F ∧
  minkowski_log_constant F ≤ 2 * height_bound_expression_diophantine_approximation_minkowski F ∧ 1 ≤ height_bound_expression_diophantine_approximation_minkowski F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def height_log_norm_formula : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ local_height_weight x ∧ local_height_weight x ≤ log_house x ∧ local_height_weight (x * y) = local_height_weight x + local_height_weight y ∧
  (∀ k : ℕ, local_height_weight (x ^ k) = k * local_height_weight x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * local_height_weight x

def log_polynomial_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ height_bound_algebraic_number_theory_minkowski_2 q r F H

def ideal_span_norm_properties : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * minkowski_log_constant F

def power_approximation_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ log_house s₀ ≤ 2 * minkowski_log_constant F ∧
    r * log_house β ≤ log_house y - local_height_weight y + r * minkowski_log_constant F ∧ log_house (y * ζ ^ r) ≤ local_height_weight y + 2 * r * minkowski_log_constant F

def infinite_place_height_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    log_house n₀ ≤ (r ^ 4 + 1) * minkowski_log_constant F ∧ log_house y' ≤ log_house y + (r ^ 4 + 1) * minkowski_log_constant F ∧
    (∀ j, log_house (u j) ≤ local_height_weight y + minkowski_log_constant F) ∧ log_house (∏ j, u j ^ (ex r j - 1)) ≤ local_height_weight y + r ^ 4 * minkowski_log_constant F ∧
    (1 - 2 / (r : ℝ)) * local_height_weight y - bounded_height_framework.F.ideal_log_norm_sum (Ideal.span {y}) / finrank ℚ F ≤
      local_height_weight (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def infinite_place_house_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    log_house ζ' ≤ log_house φ + minkowski_log_constant F ∧ log_house ρ' ≤ log_house β + log_house s₀ + minkowski_log_constant F

def house_and_place_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * minkowski_log_constant F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ log_house M ≤ 2 * minkowski_log_constant F ∧ log_house t' ≤ log_house x + minkowski_log_constant F ∧
    log_house s' ≤ log_house y + 3 * minkowski_log_constant F

def auxiliary_height_bound_existence_diophantine_approximation_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (shifted_polynomial_algebraic_number_theory_minkowski j G) ≠ 0 ∧ eval ![x, y] (shifted_polynomial_algebraic_number_theory_minkowski j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    log_house x ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + minkowski_log_constant F + Real.log (finrank ℚ F + q + 1) ∧
    log_house y ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + minkowski_log_constant F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * minkowski_log_constant F ∧
    log_house (eval ![x, y] (shifted_polynomial_algebraic_number_theory_minkowski j G)) ≤ H + Real.log (q + 1) + q * (diophantine_approximation_height_bounds.ht ((a : F) / b) + minkowski_log_constant F) ∧
    bounded_height_framework.F.ideal_log_norm_sum (Ideal.span {eval ![x, y] (shifted_polynomial_algebraic_number_theory_minkowski j G)}) / finrank ℚ F ≤ valuation_sum_over_height_one_spectrum q G a b + minkowski_log_constant F ∧
    ∀ i, log_house ((shifted_polynomial_algebraic_number_theory_minkowski j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure solution_constraints_structure {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H h N : ℝ)
    (j : ℕ) (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (constraint_system_algebraic_number_theory_minkowski r K (shifted_polynomial_algebraic_number_theory_minkowski j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (shifted_polynomial_algebraic_number_theory_minkowski j G) ≠ 0
  nonzero_iff_nonvanishing : eval_mv_poly_at_z j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, log_house ((shifted_polynomial_algebraic_number_theory_minkowski j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : log_house s₀ ≤ 2 * minkowski_log_constant F ∧ log_house n₀ ≤ (r ^ 4 + 1) * minkowski_log_constant F ∧ log_house M ≤ 2 * minkowski_log_constant F
  value : log_house (eval_mv_poly_at_z j G z) ≤ H + Real.log (q + 1) + q * (h + minkowski_log_constant F)
  point : log_house (z (.inl 0)) ≤ h + minkowski_log_constant F + Real.log (finrank ℚ F + q + 1) ∧ log_house (z (.inl 1)) ≤ h + minkowski_log_constant F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ local_height_weight (z (.inl 0))
  unit : r * log_house (z (.inl 2)) ≤ log_house (eval_mv_poly_at_z j G z) - local_height_weight (eval_mv_poly_at_z j G z) + r * minkowski_log_constant F ∧
    log_house (z (.inl 3)) ≤ local_height_weight (eval_mv_poly_at_z j G z) + 2 * r * minkowski_log_constant F
  power_param : K * local_height_weight (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * local_height_weight (eval_mv_poly_at_z j G z) - N - minkowski_log_constant F) ≤
    local_height_weight (z (.inl 7))
  house_bound_6 : log_house (z (.inl 7)) ≤ K * log_house (z (.inl 0)) + local_height_weight (eval_mv_poly_at_z j G z) + r ^ 4 * minkowski_log_constant F
  sizes : log_house (z (.inl 4)) ≤ log_house (z (.inl 7)) + minkowski_log_constant F ∧ log_house (z (.inl 5)) ≤ log_house (z (.inl 2)) + 3 * minkowski_log_constant F ∧
    log_house (z (.inl 6)) ≤ log_house (eval_mv_poly_at_z j G z) + (r ^ 4 + 1) * minkowski_log_constant F ∧
    log_house (z (.inl 8)) ≤ log_house (z (.inl 1)) + 3 * minkowski_log_constant F ∧ log_house (z (.inl 9)) ≤ log_house (z (.inl 0)) + minkowski_log_constant F ∧
    ∀ i, log_house (z (.inr i)) ≤ local_height_weight (eval_mv_poly_at_z j G z) + minkowski_log_constant F

def existence_of_constrained_solution : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    solution_constraints_structure q r K G H (diophantine_approximation_height_bounds.ht ((a : F) / b)) (valuation_sum_over_height_one_spectrum q G a b) j z s₀ n₀ M

def solution_propagation : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H → height_bound_algebraic_number_theory_minkowski_2 q r F H ≤ h →
  solution_constraints_structure q r K G H h N j z s₀ n₀ M →
  auxiliary_structure_height_bound_framework_4 q r K (shifted_polynomial_algebraic_number_theory_minkowski j G) h N (local_height_weight (eval_mv_poly_at_z j G z)) (height_bound_algebraic_number_theory_minkowski_2 q r F H) z s₀ n₀ M

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
