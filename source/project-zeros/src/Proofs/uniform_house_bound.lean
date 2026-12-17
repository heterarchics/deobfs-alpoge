module
public import Proofs.evaluation_subspace_matrix

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.house_bound_coefficients

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

omit [IsGalois ℚ L] in
theorem house_bound_linear_poly_product {P : (𝓞 L)[X]} {B c : ℝ}
    (hP : ∀ n, NumberField.house ((P.coeff n : 𝓞 L) : L) ≤ B) (a b : 𝓞 L)
    (hab : NumberField.house (a : L) + NumberField.house (b : L) ≤ c) (n : ℕ) :
    NumberField.house (((P * (C a * X + C b)).coeff n : 𝓞 L) : L) ≤ B * c := by
  have hB : 0 ≤ B := le_trans (NumberField.house_nonneg _) (hP 0)
  have ha0 := NumberField.house_nonneg (a : L)
  have corollary_Q := NumberField.house_nonneg (b : L)
  have hmul : ∀ (x y : 𝓞 L), NumberField.house ((x : L)) ≤ B →
      NumberField.house (((x * y : 𝓞 L)) : L) ≤ B * NumberField.house (y : L) := fun x y hx => by
    push_cast
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hx (NumberField.house_nonneg _))
  have hrw : P * (C a * X + C b) = P * C a * X + P * C b := by ring
  rw [hrw, coeff_add, coeff_mul_C]
  rcases n with _ | n
  · rw [coeff_mul_X_zero, zero_add]
    calc _ ≤ B * NumberField.house (b : L) := hmul _ _ (hP 0)
      _ ≤ B * c := mul_le_mul_of_nonneg_left (by linarith) hB
  · rw [coeff_mul_X, coeff_mul_C]
    calc _ ≤ NumberField.house (((P.coeff n * a : 𝓞 L)) : L)
          + NumberField.house (((P.coeff (n + 1) * b : 𝓞 L)) : L) := by
          push_cast
          exact NumberField.house_add_le _ _
      _ ≤ B * NumberField.house (a : L) + B * NumberField.house (b : L) :=
          add_le_add (hmul _ _ (hP n)) (hmul _ _ (hP (n + 1)))
      _ ≤ B * c := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hab hB

omit [IsGalois ℚ L] in
theorem house_bound_matrix_product_coefficients {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {c : ℝ}
    (hg : ∀ v, NumberField.house ((g v 0 0 : 𝓞 L) : L) + NumberField.house ((g v 0 1 : 𝓞 L) : L) ≤ c)
    (s : Finset (Fin k)) : ∀ {P : (𝓞 L)[X]} {B : ℝ},
    (∀ n, NumberField.house ((P.coeff n : 𝓞 L) : L) ≤ B) → ∀ n,
    NumberField.house (((P * ∏ v ∈ s, matrix_step_filtration_foundations.matrix_row_to_poly (g v) 0).coeff n : 𝓞 L) : L) ≤ B * c ^ s.card := by
  induction s using Finset.induction_on with
  | empty => intro P B hP n; simpa using hP n
  | @insert v s boolean_component_weight ih =>
    intro P B hP n
    have hrw : P * ∏ w ∈ insert v s, matrix_step_filtration_foundations.matrix_row_to_poly (g w) 0
        = (P * ∏ w ∈ s, matrix_step_filtration_foundations.matrix_row_to_poly (g w) 0) * (C (g v 0 0) * X + C (g v 0 1)) := by
      rw [Finset.prod_insert boolean_component_weight]; simp only [matrix_step_filtration_foundations.matrix_row_to_poly]; ring
    rw [hrw, Finset.card_insert_of_notMem boolean_component_weight, pow_succ, ← mul_assoc]
    exact house_bound_linear_poly_product (ih hP) _ _ (hg v) n

omit [IsGalois ℚ L] in
theorem house_bound_matrix_power_coefficients {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {c : ℝ}
    (hg : ∀ v, NumberField.house ((g v 0 0 : 𝓞 L) : L) + NumberField.house ((g v 0 1 : 𝓞 L) : L) ≤ c)
    (j : ℕ) : ∀ n,
    NumberField.house ((((∏ v, matrix_step_filtration_foundations.matrix_row_to_poly (g v) 0) ^ j).coeff n : 𝓞 L) : L) ≤ c ^ (k * j) := by
  induction j with
  | zero =>
    intro n
    have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
    have h0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    rw [pow_zero, coeff_one]
    split_ifs <;> simp [h0, h1]
  | succ j ih =>
    intro n
    have := house_bound_matrix_product_coefficients g hg Finset.univ ih n
    rw [Finset.card_univ, Fintype.card_fin, ← pow_add] at this
    rw [pow_succ, Nat.mul_succ]
    exact this

theorem exists_uniform_house_bound (k H : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : h.matrix_family_structure k), E.H ≤ H → ∀ (b : ℕ) (r m : Fin (matrix_dim k b)),
    NumberField.house ((power_product_matrix E b r m : 𝓞 L) : L) ≤ C ^ matrix_dim k b := by
  refine ⟨2 * H + 1, by have : (0 : ℝ) ≤ H := Nat.cast_nonneg H; linarith, ?_⟩
  intro E hE b r m
  have hH : (E.H : ℝ) ≤ H := by exact_mod_cast hE
  have hg : ∀ v, NumberField.house ((E.parameterized_level_map v 0 0 : 𝓞 L) : L)
      + NumberField.house ((E.parameterized_level_map v 0 1 : 𝓞 L) : L) ≤ 2 * (H : ℝ) + 1 := by
    intro v
    have h1 := E.bound v 0 0
    have h2 := E.bound v 0 1
    linarith
  have hC : (1 : ℝ) ≤ 2 * H + 1 := by have : (0 : ℝ) ≤ H := Nat.cast_nonneg H; linarith
  have hj : k * ((matrix_dim k b - 1 - m) / k) ≤ matrix_dim k b := (Nat.mul_div_le _ _).trans (by omega)
  show NumberField.house
      (((theta_element E ^ ((matrix_dim k b - 1 - m) / k) * X ^ (m : ℕ)).coeff r : 𝓞 L) : L) ≤ _
  rw [coeff_mul_X_pow']
  split_ifs with hm
  · exact (house_bound_matrix_power_coefficients (fun v => E.parameterized_level_map v) hg _ _).trans
      (pow_le_pow_right₀ hC hj)
  · have h0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    have hz : (((0 : 𝓞 L)) : L) = 0 := map_zero (algebraMap (𝓞 L) L)
    rw [hz, h0]
    positivity

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.house_bound_coefficients
