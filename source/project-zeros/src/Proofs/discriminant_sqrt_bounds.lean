module
public import Proofs.sieve_weight_constructions
public import Mathlib

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace spectral_character_approximation.Filter.norm_equivalence_bounds

open spectral_character_approximation.Filter

private lemma la_two_eq_two_fifths : la 2 = 2 / 5 := by
  have h : complement_weight 2 * A 2 = (2 / 5 : ℝ) ^ 2 := by norm_num [complement_weight, A]
  rw [la, h, Real.sqrt_sq (by norm_num)]

private lemma discriminant_determinant_nonneg : 0 ≤ det := by norm_num [det, constant_fourteen_twentyfifths, constant_six_twentyfifths, c_coeff]

private def sqrt_det_over_la_two : ℝ := Real.sqrt det / la 2

private lemma sq_eq_one_fifth : sqrt_det_over_la_two ^ 2 = 1 / 5 := by
  rw [sqrt_det_over_la_two, div_pow, Real.sq_sqrt discriminant_determinant_nonneg, la_two_eq_two_fifths]; norm_num [det, constant_fourteen_twentyfifths, constant_six_twentyfifths, c_coeff]

private lemma sqrt_det_over_la_two_nonneg : 0 ≤ sqrt_det_over_la_two := by
  rw [sqrt_det_over_la_two, la_two_eq_two_fifths]; positivity

private lemma le_one_norm_equivalence_bounds : sqrt_det_over_la_two ≤ 1 := by
  nlinarith [sq_eq_one_fifth, sqrt_det_over_la_two_nonneg]

private lemma two_factorization : linear_poly_sieve_constructions 2 = C (2 / 5 : ℝ) * (X + C (3 / 2)) := by
  show C (constant_six_twentyfifths / la 2) + C (c_coeff / la 2) * X = _
  have h1 : constant_six_twentyfifths / la 2 = 2 / 5 * (3 / 2) := by rw [la_two_eq_two_fifths]; norm_num [constant_six_twentyfifths]
  have h2 : c_coeff / la 2 = 2 / 5 := by rw [la_two_eq_two_fifths]; norm_num [c_coeff]
  rw [h1, h2, C_mul]; ring

private lemma shifted_poly_at_two_equals_constant : shifted_poly 2 = C sqrt_det_over_la_two := rfl

private def binomial_weight (r l : ℕ) : ℝ :=
  Real.sqrt (r.choose l : ℝ) * (2 / 5) ^ (r - l) * sqrt_det_over_la_two ^ l

private lemma binomial_weight_polynomial_identity (r l : ℕ) :
    C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * linear_poly_sieve_constructions 2 ^ (r - l) * shifted_poly 2 ^ l =
      C (binomial_weight r l) * (X + C (3 / 2 : ℝ)) ^ (r - l) := by
  rw [two_factorization, shifted_poly_at_two_equals_constant, mul_pow, binomial_weight]
  simp only [map_mul, map_pow]
  ring

private lemma matrix_entry_decomposition_norm_equivalence_bounds (r : ℕ) (k l : Fin (r + 1)) :
    scaled_power_matrix r 2 k l = binomial_weight r (l : ℕ) *
      ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ)) := by
  show (C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * linear_poly_sieve_constructions 2 ^ (r - (l : ℕ)) * shifted_poly 2 ^ (l : ℕ)).coeff k = _
  rw [binomial_weight_polynomial_identity, coeff_C_mul, coeff_X_add_C_pow]

private lemma binomial_coefficient_bound_norm_equivalence_bounds {n r : ℕ} (h : n ≤ r) (k : ℕ) : (n.choose k : ℝ) ≤ 2 ^ r := by
  exact_mod_cast (Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma matrix_entry_absolute_bound (r : ℕ) (k l : Fin (r + 1)) : |scaled_power_matrix r 2 k l| ≤ 4 ^ r := by
  have hs0 := sqrt_det_over_la_two_nonneg
  have h1 : Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ 2 ^ r := by
    have hC := binomial_coefficient_bound_norm_equivalence_bounds (le_refl r) (l : ℕ)
    have hp : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    calc Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ r) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 ^ r := Real.sqrt_sq (by positivity)
  have h2 : (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ)) ≤ 1 := by
    calc (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))
        ≤ (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
            (by positivity)
      _ = (3 / 5) ^ (r - (l : ℕ)) := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : sqrt_det_over_la_two ^ (l : ℕ) ≤ 1 := pow_le_one₀ hs0 le_one_norm_equivalence_bounds
  have h4 := binomial_coefficient_bound_norm_equivalence_bounds (Nat.sub_le r (l : ℕ)) (k : ℕ)
  rw [matrix_entry_decomposition_norm_equivalence_bounds, abs_of_nonneg (by unfold binomial_weight; positivity)]
  calc binomial_weight r (l : ℕ) *
        ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ))
      = Real.sqrt (r.choose (l : ℕ) : ℝ) *
          ((2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))) * sqrt_det_over_la_two ^ (l : ℕ) *
          ((r - (l : ℕ)).choose (k : ℕ) : ℝ) := by unfold binomial_weight; ring
    _ ≤ 2 ^ r * 1 * 1 * 2 ^ r := by gcongr
    _ = 4 ^ r := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

private lemma polynomial_versus_exponential_bound (r : ℕ) : ((r : ℝ) + 1) ^ 2 ≤ 4 ^ r := by
  have h : (r : ℝ) + 1 ≤ 2 ^ r := by
    induction r with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
      rw [pow_succ]; linarith
  calc ((r : ℝ) + 1) ^ 2 ≤ (2 ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma cauchy_schwarz_fin (r : ℕ) (f : Fin (r + 1) → ℝ) :
    (∑ i, |f i|) ^ 2 ≤ ((r : ℝ) + 1) * ∑ i, f i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |f i|)
  simpa [sq_abs] using this

private lemma matrix_vector_norm_bound_norm_equivalence_bounds (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2 ≤ 64 ^ r * ∑ l, g l ^ 2 := by
  have height_bound_bilinear : ∀ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2 ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) := by
    intro k
    have h1 : |(scaled_power_matrix r 2 *ᵥ g) k| ≤ 4 ^ r * ∑ l, |g l| := by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ l, scaled_power_matrix r 2 k l * g l| ≤ ∑ l, |scaled_power_matrix r 2 k l * g l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l, 4 ^ r * |g l| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (matrix_entry_absolute_bound r k l) (abs_nonneg _)
        _ = 4 ^ r * ∑ l, |g l| := by rw [Finset.mul_sum]
    calc (scaled_power_matrix r 2 *ᵥ g) k ^ 2 = |(scaled_power_matrix r 2 *ᵥ g) k| ^ 2 := (sq_abs _).symm
      _ ≤ (4 ^ r * ∑ l, |g l|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 16 ^ r * (∑ l, |g l|) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      _ ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
          mul_le_mul_of_nonneg_left (cauchy_schwarz_fin r g) (by positivity)
  have hg : 0 ≤ ∑ l, g l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2
      ≤ ∑ _k : Fin (r + 1), 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
        Finset.sum_le_sum fun k _ => height_bound_bilinear k
    _ = ((r : ℝ) + 1) ^ 2 * 16 ^ r * ∑ l, g l ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * 16 ^ r * ∑ l, g l ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (polynomial_versus_exponential_bound r) (by positivity)) hg
    _ = 64 ^ r * ∑ l, g l ^ 2 := by rw [← mul_pow]; norm_num

private def shifted_polynomial_construction (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * binomial_weight r l) * (X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))

private def unshifted_polynomial_construction (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * binomial_weight r l) * X ^ (r - (l : ℕ))

private lemma shifted_poly_coeff_equals_matrix_vector (r : ℕ) (g : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    (shifted_polynomial_construction r g).coeff k = (scaled_power_matrix r 2 *ᵥ g) k := by
  simp only [shifted_polynomial_construction, Matrix.mulVec, dotProduct, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, matrix_entry_decomposition_norm_equivalence_bounds]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma shifted_poly_degree_bound_norm_equivalence_bounds (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (shifted_polynomial_construction r g).natDegree < r + 1 := by
  have : (shifted_polynomial_construction r g).natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro l _
    calc _ ≤ ((X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))).natDegree := natDegree_C_mul_le _ _
      _ ≤ (r - (l : ℕ)) * (X + C (3 / 2 : ℝ)).natDegree := natDegree_pow_le
      _ ≤ r := by rw [natDegree_X_add_C]; omega
  omega

private lemma shifted_poly_comp_unshifted (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (shifted_polynomial_construction r g).comp (X - C (3 / 2)) = unshifted_polynomial_construction r g := by
  have h : shifted_polynomial_construction r g = (unshifted_polynomial_construction r g).comp (X + C (3 / 2)) := by
    simp [shifted_polynomial_construction, unshifted_polynomial_construction, sum_comp]
  rw [h, comp_assoc]
  simp

private lemma unshifted_poly_coefficient (r : ℕ) (g : Fin (r + 1) → ℝ) (l : Fin (r + 1)) :
    (unshifted_polynomial_construction r g).coeff (r - (l : ℕ)) = g l * binomial_weight r l := by
  simp only [unshifted_polynomial_construction, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have : r - (l : ℕ) ≠ r - (b : ℕ) := by
      have := l.isLt; have := b.isLt; have := Fin.val_ne_of_ne hb; omega
    simp [this]
  · simp

private lemma alternating_binomial_bound {r k : ℕ} (hk : k ≤ r) (m : ℕ) :
    |(-(3 / 2 : ℝ)) ^ (k - m) * (k.choose m : ℝ)| ≤ 3 ^ r := by
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), Nat.abs_cast]
  have h1 : (3 / 2 : ℝ) ^ (k - m) ≤ (3 / 2) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := binomial_coefficient_bound_norm_equivalence_bounds hk m
  calc (3 / 2 : ℝ) ^ (k - m) * (k.choose m : ℝ) ≤ (3 / 2) ^ r * 2 ^ r := by gcongr
    _ = 3 ^ r := by rw [← mul_pow]; norm_num

private lemma coeff_bound_after_shift_norm_equivalence_bounds (r : ℕ) (g : Fin (r + 1) → ℝ) (m : ℕ) :
    |((shifted_polynomial_construction r g).comp (X - C (3 / 2))).coeff m| ≤ 3 ^ r * ∑ k, |(scaled_power_matrix r 2 *ᵥ g) k| := by
  rw [comp, eval₂_eq_sum_range' C (shifted_poly_degree_bound_norm_equivalence_bounds r g), finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [coeff_C_mul, abs_mul, shifted_poly_coeff_equals_matrix_vector, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (alternating_binomial_bound (Nat.lt_succ_iff.mp k.isLt) m)
    (abs_nonneg _)

private lemma lower_bound_four_twentyfifths_pow (r l : ℕ) (hl : l ≤ r) : (4 / 25 : ℝ) ^ r ≤ binomial_weight r l ^ 2 := by
  have hc : (1 : ℝ) ≤ (r.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have e1 : ((2 / 5 : ℝ) ^ (r - l)) ^ 2 = (4 / 25) ^ (r - l) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (sqrt_det_over_la_two ^ l) ^ 2 = (1 / 5) ^ l := by rw [← pow_mul, mul_comm, pow_mul, sq_eq_one_fifth]
  have h : binomial_weight r l ^ 2 = (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l := by
    rw [binomial_weight, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), e1, e2]
  rw [h]
  calc (4 / 25 : ℝ) ^ r = 1 * (4 / 25) ^ (r - l) * (4 / 25) ^ l := by
        rw [one_mul, ← pow_add, Nat.sub_add_cancel hl]
    _ ≤ (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
          (pow_le_pow_left₀ (by norm_num) (by norm_num) l) (by positivity) (by positivity)

private lemma sum_sq_upper_bound_transform (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ l, g l ^ 2 ≤ 225 ^ r * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2 := by
  have hY : 0 ≤ ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcol : ∀ l : Fin (r + 1),
      g l ^ 2 ≤ (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2) := by
    intro l
    have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
    have h1 : |g l * binomial_weight r l| ≤ 3 ^ r * ∑ k, |(scaled_power_matrix r 2 *ᵥ g) k| := by
      rw [← unshifted_poly_coefficient, ← shifted_poly_comp_unshifted]; exact coeff_bound_after_shift_norm_equivalence_bounds r g _
    have h2 : (g l * binomial_weight r l) ^ 2 ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2) := by
      calc (g l * binomial_weight r l) ^ 2 = |g l * binomial_weight r l| ^ 2 := (sq_abs _).symm
        _ ≤ (3 ^ r * ∑ k, |(scaled_power_matrix r 2 *ᵥ g) k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 9 ^ r * (∑ k, |(scaled_power_matrix r 2 *ᵥ g) k|) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (cauchy_schwarz_fin r _) (by positivity)
    have h4 : g l ^ 2 * (4 / 25) ^ r ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2) :=
      (mul_le_mul_of_nonneg_left (lower_bound_four_twentyfifths_pow r l hl) (sq_nonneg _)).trans
        (by rw [← mul_pow]; exact h2)
    calc g l ^ 2 = g l ^ 2 * (4 / 25) ^ r * (25 / 4) ^ r := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2) * (25 / 4) ^ r :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  calc ∑ l, g l ^ 2
      ≤ ∑ _l : Fin (r + 1), (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2) :=
        Finset.sum_le_sum fun l _ => hcol l
    _ = ((r : ℝ) + 1) ^ 2 * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (polynomial_versus_exponential_bound r) (by positivity)) hY
    _ = 225 ^ r * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2 := by rw [← mul_pow, ← mul_pow]; norm_num

theorem norm_equivalence_exists_K : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (g : Fin (r + 1) → ℝ),
    ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2 ≤ K ^ r * ∑ l, g l ^ 2 ∧
      ∑ l, g l ^ 2 ≤ K ^ r * ∑ k, (scaled_power_matrix r 2 *ᵥ g) k ^ 2 := by
  refine ⟨1000, by norm_num, fun r g => ⟨?_, ?_⟩⟩
  · exact (matrix_vector_norm_bound_norm_equivalence_bounds r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (sum_sq_upper_bound_transform r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end spectral_character_approximation.Filter.norm_equivalence_bounds
