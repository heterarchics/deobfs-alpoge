import Proofs.analytic_equiv_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.symplectic_congruence_valuation
open matrix_quadratic_form_bounds.number_theoretic_transfer Polynomial

def rational_submodule (f : ℤ[X]) (B : ℝ) : Prop := ∀ i, |(f.coeff i : ℝ)| ≤ B
theorem height_bound_mul_linear_factor {f : ℤ[X]} {B W : ℝ} (h : rational_submodule f B) {a b : ℤ} (w : |(a : ℝ)| + |(b : ℝ)| ≤ W) :
    rational_submodule (f * (C a + X * C b)) (B * W) := fun i => by
  have e_base_sequence : 0 ≤ B := (abs_nonneg _).trans (h 0)
  have k : |((f * X).coeff i : ℝ)| ≤ B := by
    cases i
    · simpa using e_base_sequence
    · rw [coeff_mul_X]; exact h _
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_C, Int.cast_add, Int.cast_mul, Int.cast_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right k (abs_nonneg _))).trans (mul_add B _ _ ▸ mul_le_mul_of_nonneg_left w e_base_sequence)
theorem height_bound_mul_product_linear_factors {d : Type} {f : ℤ[X]} {B W : ℝ} (h : rational_submodule f B) {a b : d → ℤ} (w : ∀ i, |(a i : ℝ)| + |(b i : ℝ)| ≤ W)
    (m : d → ℕ) (s : Finset d) : rational_submodule (f * ∏ i ∈ s, (C (a i) + X * C (b i)) ^ m i) (B * W ^ ∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, mul_comm (_ ^ m j), ← mul_assoc, add_comm (m j)]
    induction m j with
    | zero => simpa using ih
    | succ n ih' => rw [pow_succ, ← mul_assoc, ← add_assoc, pow_succ, ← mul_assoc B]; exact height_bound_mul_linear_factor ih' (w j)

theorem valuation_ring_approximation_property_holds : all_embeddings_extend := by
  intro d _ h Y Z q a o ⟨s1, s2⟩ q0 field_extension_valuation_closure hb
  have weighted_finsupp_sum_def : 1 ≤ Real.exp Z := le_trans (by exact_mod_cast q0) field_extension_valuation_closure
  have E2 : 2 * (Real.exp Z * Real.exp Z) ≤ Real.exp (2 * Z + 1) := by
    rw [two_mul Z, Real.exp_add, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by positivity)
  have half_rank : ∀ m ∈ h.support, ∑ i ∈ m.support, m i ≤ h.totalDegree := fun m hm => MvPolynomial.le_totalDegree hm
  refine ⟨∑ m ∈ h.support, C (h.coeff m * q ^ (h.totalDegree - ∑ i ∈ m.support, m i)) *
    ∏ i ∈ m.support, (C (a i) + X * C (q * o i)) ^ m i, le_trans (Nat.cast_le.2 ?_) s1, fun i => ?_, fun t => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_le _ _).trans
      (((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (half_rank m hm))
    exact (natDegree_pow_le_of_le _ (by compute_degree)).trans (mul_one _).le
  · rw [finsetSum_coeff, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun m =>
      |(h.coeff m : ℝ)| * Real.exp (2 * Z + 1) ^ h.totalDegree) fun m hm => ?_).trans ?_)
    · rw [← pow_sub_mul_pow _ (half_rank m hm), ← mul_assoc]
      refine height_bound_mul_product_linear_factors (fun j => ?_) (fun j => ?_) m _ i
      · rw [coeff_C]
        split_ifs
        · push_cast
          rw [abs_mul, abs_pow, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith) _) (abs_nonneg _)
        · rw [Int.cast_zero, abs_zero]; positivity
      · push_cast
        rw [abs_mul, Nat.abs_cast]
        nlinarith [(hb j).1, mul_le_mul field_extension_valuation_closure (hb j).2 (abs_nonneg _) (by positivity)]
    · rw [← Finset.sum_mul, show Y * (2 * Z + 2) = Y + Y * (2 * Z + 1) by ring, Real.exp_add Y, ← Real.exp_nat_mul]
      exact mul_le_mul s2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right s1
        (by linarith [Real.one_le_exp_iff.1 weighted_finsupp_sum_def]))) (by positivity) (by positivity)
  · have qc : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
    rw [int_to_complex_polynomial, MvPolynomial.eval_map, MvPolynomial.eval₂_eq, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have : ∀ i, aeval t (C (a i) + X * C (q * o i) : ℤ[X]) =
        q * ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) i := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, aeval_C, aeval_X, eq_intCast,
        Int.cast_natCast, map_intCast, map_natCast]
      field_simp
    rw [map_mul, map_prod, aeval_C]
    simp only [map_pow, this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← pow_sub_mul_pow (q : ℂ) (half_rank m hm)]
    simp only [eq_intCast]
    push_cast
    ring

end matrix_quadratic_form_bounds.symplectic_congruence_valuation
