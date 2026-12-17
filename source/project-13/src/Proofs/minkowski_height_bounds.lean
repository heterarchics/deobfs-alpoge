import Proofs.minkowski_subspace_constraints
import Proofs.dehomog_bezout_height
import Proofs.house_bound_embeddings

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def minkowski_log_constant (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * approximation_constant F)

def height_bound_expression_diophantine_approximation_minkowski (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F

def eval_mv_poly_at_z {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (substitute_polynomial j G)

def basic_bounds_conjunction : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F ∧ 2 ≤
    approximation_constant F ∧
  minkowski_log_constant F ≤ 2 * height_bound_expression_diophantine_approximation_minkowski F ∧ 1 ≤ height_bound_expression_diophantine_approximation_minkowski F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤
      (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def height_log_norm_formula : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ normalized_norm x ∧ normalized_norm x ≤ log_house x ∧ normalized_norm (x * y) = normalized_norm x + normalized_norm y ∧
  (∀ k : ℕ, normalized_norm (x ^ k) = k * normalized_norm x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * normalized_norm x

def log_polynomial_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ height_bound_algebraic_number_theory_minkowski_2 q r F H

def ideal_span_norm_properties : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) ≤
        max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * minkowski_log_constant F

def unit_decomposition_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ log_house s₀ ≤ 2 * minkowski_log_constant F ∧
    r * log_house β ≤ log_house y - normalized_norm y + r * minkowski_log_constant F ∧ log_house (y * ζ ^ r) ≤ normalized_norm y + 2 * r * minkowski_log_constant F

def infinite_place_height_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y =
      (∏ j, u j ^ ex r j) * y' ∧
    log_house n₀ ≤ (r ^ 4 + 1) * minkowski_log_constant F ∧ log_house y' ≤ log_house y + (r ^ 4 + 1) * minkowski_log_constant F ∧
    (∀ j, log_house (u j) ≤ normalized_norm y + minkowski_log_constant F) ∧ log_house (∏ j, u j ^ (ex r j - 1)) ≤
        normalized_norm y + r ^ 4 * minkowski_log_constant F ∧
    (1 - 2 / (r : ℝ)) * normalized_norm y - bounded_height_framework.F.ideal_log_norm_sum (Ideal.span {y}) / finrank ℚ F ≤
      normalized_norm (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def infinite_place_house_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β =
    s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    log_house ζ' ≤ log_house φ + minkowski_log_constant F ∧ log_house ρ' ≤ log_house β + log_house s₀ + minkowski_log_constant F

def house_and_place_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * minkowski_log_constant F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ log_house M ≤ 2 * minkowski_log_constant F ∧ log_house t' ≤ log_house x + minkowski_log_constant F ∧
    log_house s' ≤ log_house y + 3 * minkowski_log_constant F

def auxiliary_polynomial_evaluation_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (substitute_polynomial j G) ≠ 0 ∧ eval ![x, y] (substitute_polynomial j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    log_house x ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + minkowski_log_constant F + Real.log (finrank ℚ F + q + 1) ∧
    log_house y ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + minkowski_log_constant F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * minkowski_log_constant F ∧
    log_house (eval ![x, y] (substitute_polynomial j G)) ≤ H + Real.log (q + 1) + q *
               (diophantine_approximation_height_bounds.ht ((a : F) / b) + minkowski_log_constant F) ∧
    bounded_height_framework.F.ideal_log_norm_sum (Ideal.span {eval ![x, y] (substitute_polynomial j G)}) / finrank ℚ F ≤
        valuation_sum_height q G a b + minkowski_log_constant F ∧
    ∀ i, log_house ((substitute_polynomial j G).coeff i) ≤ H + q * Real.log
        (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure solution_data_structure_diophantine_approximation_minkowski {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (H h N : ℝ)
    (j : ℕ) (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (constraint_system_algebraic_number_theory_minkowski r K (substitute_polynomial j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (substitute_polynomial j G) ≠ 0
  nonzero_iff_nonvanishing : eval_mv_poly_at_z j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, log_house ((substitute_polynomial j G).coeff i) ≤
      H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : log_house s₀ ≤ 2 * minkowski_log_constant F ∧ log_house n₀ ≤ (r ^ 4 + 1) * minkowski_log_constant F ∧ log_house M ≤ 2 * minkowski_log_constant F
  value : log_house (eval_mv_poly_at_z j G z) ≤ H + Real.log (q + 1) + q * (h + minkowski_log_constant F)
  point : log_house (z (.inl 0)) ≤ h + minkowski_log_constant F + Real.log (finrank ℚ F + q + 1) ∧ log_house (z (.inl 1)) ≤
      h + minkowski_log_constant F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ normalized_norm (z (.inl 0))
  unit : r * log_house (z (.inl 2)) ≤ log_house (eval_mv_poly_at_z j G z) - normalized_norm (eval_mv_poly_at_z j G z) + r * minkowski_log_constant F ∧
    log_house (z (.inl 3)) ≤ normalized_norm (eval_mv_poly_at_z j G z) + 2 * r * minkowski_log_constant F
  power_param : K * normalized_norm (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * normalized_norm
      (eval_mv_poly_at_z j G z) - N - minkowski_log_constant F) ≤
    normalized_norm (z (.inl 7))
  house_bound : log_house (z (.inl 7)) ≤ K * log_house (z (.inl 0)) + normalized_norm
      (eval_mv_poly_at_z j G z) + r ^ 4 * minkowski_log_constant F
  sizes : log_house (z (.inl 4)) ≤ log_house (z (.inl 7)) + minkowski_log_constant F ∧ log_house (z (.inl 5)) ≤
      log_house (z (.inl 2)) + 3 * minkowski_log_constant F ∧
    log_house (z (.inl 6)) ≤ log_house (eval_mv_poly_at_z j G z) + (r ^ 4 + 1) * minkowski_log_constant F ∧
    log_house (z (.inl 8)) ≤ log_house (z (.inl 1)) + 3 * minkowski_log_constant F ∧ log_house (z (.inl 9)) ≤
               log_house (z (.inl 0)) + minkowski_log_constant F ∧
    ∀ i, log_house (z (.inr i)) ≤ normalized_norm (eval_mv_poly_at_z j G z) + minkowski_log_constant F

def solution_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    solution_data_structure_diophantine_approximation_minkowski q r K G H (diophantine_approximation_height_bounds.ht ((a : F) / b)) (valuation_sum_height q G a b) j z s₀ n₀ M

def solution_implies_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H →
      height_bound_algebraic_number_theory_minkowski_2 q r F H ≤ h →
  solution_data_structure_diophantine_approximation_minkowski q r K G H h N j z s₀ n₀ M →
  schmidt_subspace_condition_algebraic_number_theory_minkowski q r K (substitute_polynomial j G) h N (normalized_norm (eval_mv_poly_at_z j G z)) (height_bound_algebraic_number_theory_minkowski_2 q r F H) z s₀ n₀ M

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open bounded_height_framework.algebraic_number_theory_minkowski

theorem main_theorem_from_hypotheses_diophantine_approximation_minkowski (hE : log_polynomial_bound) (hR : solution_existence) (hF : solution_implies_bound) :
    existence_of_subspace_data := by
  intro F _ _ q r K G H a b hr hG hH hc hb boolean_component_weight hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb boolean_component_weight ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski

private lemma exp_two_gt_six : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_six_lt_two_diophantine_approximation_minkowski : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_two_gt_six

private lemma log_four_lt_two_diophantine_approximation_minkowski : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_two_gt_six])

private lemma weighted_degree_condition_implies_degree_at_least_one (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma house_degree_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma log_six_plus_rank_plus_minkowski_bound (F : Type) [Field F] [NumberField F] :
    minkowski_log_constant F = Real.log 6 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [weighted_degree_condition_implies_degree_at_least_one F]
  unfold minkowski_log_constant approximation_constant
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem basic_bounds_proved : basic_bounds_conjunction := by
  intro F _ _
  have hd := weighted_degree_condition_implies_degree_at_least_one F
  have hL := house_degree_nonneg F
  have log_le_id : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have H_product_rule : 0 ≤ Real.log (finrank ℚ F) * normalized_log_discriminant_algebraic_number_theory_minkowski F := mul_nonneg log_le_id hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold approximation_constant
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp hL
    nlinarith
  · rw [log_six_plus_rank_plus_minkowski_bound]
    unfold height_bound_expression_diophantine_approximation_minkowski
    nlinarith [log_six_lt_two_diophantine_approximation_minkowski]
  · unfold height_bound_expression_diophantine_approximation_minkowski
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have integral_valued_implies_bounded_denominator : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by
      nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) integral_valued_implies_bounded_denominator.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [log_four_lt_two_diophantine_approximation_minkowski, mul_nonneg log_le_id hlq]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

namespace height_log_norm_formula

variable {F : Type} [Field F] [NumberField F]

theorem log_abs_int_norm_eq (x : 𝓞 F) (hx : x ≠ 0) :
    bounded_height_framework.negation_vector (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := bounded_height_framework.F.house_function_and_height_multiplicativity.norm_ge_one_for_nonzero_integer x hx
  unfold bounded_height_framework.negation_vector
  rw [max_eq_right h1]

theorem log_abs_int_norm_eq_finrank_times_height (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * normalized_norm x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normalized_norm
  rw [log_abs_int_norm_eq x hx, mul_div_cancel₀ _ hd.ne']

theorem height_log_norm_formula_2 (x : 𝓞 F) (hx : x ≠ 0) :
    normalized_norm x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold normalized_norm
  rw [log_abs_int_norm_eq x hx]

end height_log_norm_formula

open height_log_norm_formula in
theorem height_function_properties_holds_diophantine_approximation_minkowski_3 : height_log_norm_formula := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (bounded_height_framework.F.height_axioms_prop_algebraic_height_and_house_bound_2 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, log_abs_int_norm_eq_finrank_times_height x hx⟩
  · rw [height_log_norm_formula_2 x hx]
    exact div_nonneg hlo hd.le
  · rw [height_log_norm_formula_2 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [height_log_norm_formula_2 x hx, height_log_norm_formula_2 y hy, height_log_norm_formula_2 (x * y) (mul_ne_zero hx hy), ← add_div,
        map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [height_log_norm_formula_2 x hx, height_log_norm_formula_2 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow,
        Real.log_pow,
      mul_div_assoc]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski

namespace log_polynomial_bound

private lemma log_bound_by_polynomial_log_polynomial_bound (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have nonvanishing_log_representation : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end log_polynomial_bound

theorem log_bound_from_basic_bounds (hC : basic_bounds_conjunction) : log_polynomial_bound := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, nonvanishing_log_representation⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_log_nonneg_5 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤
        q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := log_polynomial_bound.log_bound_by_polynomial_log_polynomial_bound q r hr
  have mixed_sub : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      height_bound_expression_diophantine_approximation_minkowski F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold height_bound_expression_diophantine_approximation_minkowski
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have second_order_expansion_identity_derivation_extension : height_bound_expression_diophantine_approximation_minkowski F * (2 + Real.log ((q : ℝ) + 1)) ≤
      height_bound_expression_diophantine_approximation_minkowski F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : height_bound_expression_diophantine_approximation_minkowski F * (100 * ((q : ℝ) + r) ^ 5) ≤ height_bound_algebraic_number_theory_minkowski_2 q r F H := by
    unfold height_bound_algebraic_number_theory_minkowski_2
    rw [show (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) = height_bound_expression_diophantine_approximation_minkowski F from rfl]
    nlinarith
  exact (nonvanishing_log_representation q).trans (mixed_sub.trans (second_order_expansion_identity_derivation_extension.trans step3))

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

namespace infinite_place_house_bounds
variable {F : Type} [Field F] [NumberField F]

theorem infinitePlace_le_house (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem house_bound_from_places (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem house_bound_from_placewise {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : log_house x ≤ Real.log C + Real.log K := by
  unfold log_house
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (house_bound_from_places _ (by positivity) h))

theorem log_degree_le_mahler (hμ : 2 ≤ approximation_constant F) : Real.log (approximation_constant F) ≤ minkowski_log_constant F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem infinite_place_mul (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem infinite_place_sub_triangle_infinite_place_poly_bounds (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end infinite_place_house_bounds

open infinite_place_house_bounds in
theorem auxiliary_linear_combination_from_approximation_and_bounds (hR : division_approximation_property_algebraic_number_theory_minkowski) (hC : basic_bounds_conjunction) : infinite_place_house_bounds := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ approximation_constant F := (hC F).2.1
  have nonvanishing_log_representation := log_degree_le_mahler hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := house_bound_from_placewise (x := ζ - c * φ) (by linarith)
        (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((infinitePlace_le_house _ w).trans (le_max_right _ _))
          (by linarith))
    have e : log_house φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * approximation_constant F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (infinitePlace_le_house (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (infinitePlace_le_house (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have H_product_rule := infinite_place_mul w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at H_product_rule
      have hsub := infinite_place_sub_triangle_infinite_place_poly_bounds w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [infinite_place_mul] at hsub
      have hr := hc w
      have beta_ne_zero : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have h_delta_bound_2 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have phi_bound : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤
          w (φ : F) * (w (s₀ : F) + approximation_constant F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr beta_ne_zero]
      have graded_eigenvector_fixed : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + approximation_constant F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have double_poly_map : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have implication_chain_3 : approximation_constant F * w (β : F) ≤
          approximation_constant F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans double_poly_map) (by linarith)
      have galois_division_valuation : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := house_bound_from_placewise (by linarith)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : log_house β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : log_house s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have eval_rename_sum_inr_eq_aeval_map : minkowski_log_constant F = Real.log (3 * approximation_constant F) := rfl
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end
