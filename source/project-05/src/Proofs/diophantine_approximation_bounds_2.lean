module
public import Proofs.valuation_height_bounds_13
public import Proofs.prime_gap_resultant_bound

@[expose] public section

namespace valuation_height_bounds_4

open Real Polynomial diophantine_approximation_height_bounds NumberField

private lemma radical_le_self_valuation_height_bounds_5_3 {m : ℕ} (hm : 0 < m) : radical_diophantine_approximation_height_bounds m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma floor_abs_product_bound {b F : ℤ} (h : b * F ≠ 0) :
    (radical_diophantine_approximation_height_bounds (b * F).natAbs : ℝ) ≤ |(b : ℝ)| * |(F : ℝ)| := by
  have h1 : radical_diophantine_approximation_height_bounds (b * F).natAbs ≤ (b * F).natAbs := radical_le_self_valuation_height_bounds_5_3 (Int.natAbs_pos.2 h)
  have h2 : ((b * F).natAbs : ℝ) = |(b : ℝ)| * |(F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
  rw [← h2]
  exact_mod_cast h1

def diophantine_approximation_bound_property_valuation_height_bounds_5 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = n →
    ∀ partial_sum_of_derivative_norms : ℕ, 2 ≤ partial_sum_of_derivative_norms → (∀ i, |f.coeff i| ≤ (partial_sum_of_derivative_norms : ℤ)) → ∀ a b : ℤ, IsCoprime a b →
      homogenized_polynomial_value f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (partial_sum_of_derivative_norms : ℝ) ^ A n j * |(homogenized_polynomial_value f a b : ℝ)|

def reindex_bound_function (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ := M n j

theorem bound_property_from {M : ℕ → ℕ → ℕ} (h : resultant_height_bound_explicit M) :
    diophantine_approximation_bound_property_valuation_height_bounds_5 (reindex_bound_function M) := by
  intro n j f hsep total_coeff_degree partial_sum_of_derivative_norms h_def_2 h_deg a b hab hF
  subst total_coeff_degree
  have partial_sum_ge_two : (2 : ℝ) ≤ partial_sum_of_derivative_norms := by exact_mod_cast h_def_2
  have h_partial_sum_ge_one : (1 : ℝ) ≤ (partial_sum_of_derivative_norms : ℝ) ^ reindex_bound_function M f.natDegree j :=
    one_le_pow₀ (by linarith)
  have h_eval_abs_ge_one : 1 ≤ |(homogenized_polynomial_value f a b : ℝ)| := by
    have : (1 : ℤ) ≤ |homogenized_polynomial_value f a b| := Int.one_le_abs hF
    exact_mod_cast this
  by_cases hb : b = 0
  · subst hb
    have ha : IsUnit a := isCoprime_zero_right.1 hab
    have imaginary_part_inequality : |(a : ℝ)| = 1 := by
      rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
    rw [imaginary_part_inequality, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le h_partial_sum_ge_one h_eval_abs_ge_one
  · set H := max |(a : ℝ)| |(b : ℝ)| with hH
    have hbF : b * homogenized_polynomial_value f a b ≠ 0 := mul_ne_zero hb hF
    have h1 := h f hsep partial_sum_of_derivative_norms j h_def_2 h_deg a b hab hbF
    have hb1 : 1 ≤ |(b : ℝ)| := by
      have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      exact_mod_cast this
    have h_b_dvd_h : |(b : ℝ)| ≤ H := le_max_right _ _
    have h_alg_indep_apply : 0 < H := by linarith
    have delta_bound_hypothesis := floor_abs_product_bound hbF
    have h2 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (partial_sum_of_derivative_norms : ℝ) ^ reindex_bound_function M f.natDegree j * |(homogenized_polynomial_value f a b : ℝ)| * H := by
      calc H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1))
          ≤ (partial_sum_of_derivative_norms : ℝ) ^ M f.natDegree j * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ) := h1
        _ ≤ (partial_sum_of_derivative_norms : ℝ) ^ M f.natDegree j * (|(b : ℝ)| * |(homogenized_polynomial_value f a b : ℝ)|) := by
          gcongr
        _ ≤ (partial_sum_of_derivative_norms : ℝ) ^ M f.natDegree j * (H * |(homogenized_polynomial_value f a b : ℝ)|) := by
          gcongr
        _ = (partial_sum_of_derivative_norms : ℝ) ^ reindex_bound_function M f.natDegree j * |(homogenized_polynomial_value f a b : ℝ)| * H := by
          rw [reindex_bound_function]; ring
    have h3 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) =
        H ^ ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) * H := by
      rw [show (f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
          ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) + 1 by ring, Real.rpow_add h_alg_indep_apply, Real.rpow_one]
    rw [h3] at h2
    exact le_of_mul_le_mul_right h2 h_alg_indep_apply

theorem reindex_preserves_computability {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (reindex_bound_function M) := by
  exact hM

theorem monotone_in_M_valuation_height_bounds_5 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) (n j : ℕ) :
    reindex_bound_function M n j ≤ reindex_bound_function M' n j := by
  exact hMM' n j

theorem implies_valuation_height_bounds_5_3 {A : ℕ → ℕ → ℕ} (h : diophantine_approximation_bound_property_valuation_height_bounds_5 A) :
    coprime_resultant_lower_bound := by
  intro n ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep total_coeff_degree partial_sum_of_derivative_norms h_def_2 h_deg a b hab hF
  set N : ℕ := ⌈partial_sum_of_derivative_norms⌉₊ with hN
  have h_sum_le_n : partial_sum_of_derivative_norms ≤ N := Nat.le_ceil partial_sum_of_derivative_norms
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := le_trans h_def_2 h_sum_le_n
    exact_mod_cast this
  have h_coeff_bound_13 : ∀ i, |f.coeff i| ≤ (N : ℤ) := by
    intro i
    have : |(f.coeff i : ℝ)| ≤ (N : ℝ) := le_trans (h_deg i) h_sum_le_n
    exact_mod_cast this
  have h1 := h n j f hsep total_coeff_degree N hN2 h_coeff_bound_13 a b hab hF
  have one_le_h : 1 ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases hb : b = 0
    · subst hb
      have ha : IsUnit a := isCoprime_zero_right.1 hab
      have imaginary_part_inequality : |(a : ℝ)| = 1 := by
        rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
      rw [imaginary_part_inequality]
      exact le_max_left _ _
    · have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast this
      exact le_trans this (le_max_right _ _)
  have exp_nilpotent_intertiner : (n : ℝ) - 2 - ε ≤ (n : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
    have : 1 / ((j : ℝ) + 1) < ε := hj
    linarith
  have h_factorial_bound_2 : (N : ℝ) ≤ partial_sum_of_derivative_norms ^ (2 : ℝ) := by
    have hlt : (N : ℝ) < partial_sum_of_derivative_norms + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Real.rpow_two]
    nlinarith
  have h_exp_bound_6 : (N : ℝ) ^ A n j ≤ partial_sum_of_derivative_norms ^ (2 * (A n j : ℝ)) := by
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_factorial_bound_2 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_h exp_nilpotent_intertiner
    _ ≤ (N : ℝ) ^ A n j * |(homogenized_polynomial_value f a b : ℝ)| := h1
    _ ≤ partial_sum_of_derivative_norms ^ (2 * (A n j : ℝ)) * |(homogenized_polynomial_value f a b : ℝ)| := by
      gcongr

end valuation_height_bounds_4
