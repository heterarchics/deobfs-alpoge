import Proofs.gaussian_kernel_bounds
import Proofs.matrix_analytic_derivative

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {K : ℕ} {p : (ν → ℝ) → ℂ}

omit [DecidableEq ν] in
private theorem good_bound_structure_ackermann_iterate_bounds_3.maps_to_zero (k : good_bound_structure_ackermann_iterate_bounds_3 0 Ω) (x : ν → ℝ) : x = 0 := by
  have h := k x
  rw [Nat.cast_zero, zero_mul] at h
  funext i
  exact pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans h) (sq_nonneg _))

omit [DecidableEq ν] in
private theorem good_bound_structure_ackermann_iterate_bounds_3.nonneg_matrix_quadratic_forms (k : good_bound_structure_ackermann_iterate_bounds_3 K Ω) (x : ν → ℝ) : 0 ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω x := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [k.maps_to_zero x]
    simp [imaginary_quadratic_form_matrix_quadratic_forms]
  · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact (mul_nonneg_iff_of_pos_left hK').1 ((Finset.sum_nonneg fun i _ => sq_nonneg (x i)).trans (k x))

omit [DecidableEq ν] in
theorem good_bound_structure_ackermann_iterate_bounds_3.product_decay_bound_matrix_quadratic_forms (k : good_bound_structure_ackermann_iterate_bounds_3 K Ω) (hp : exp_growth_bound_matrix_quadratic_forms p) (s x : ν → ℝ) : ‖p x * gaussian_kernel Ω s x‖ ≤
    3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * imaginary_quadratic_form_matrix_quadratic_forms Ω x)) * Real.exp (-∑ i, |x i|) := by
  have hq := k.nonneg_matrix_quadratic_forms x
  have h1 : 2 * ∑ i, |x i| ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω x + (K * Fintype.card ν : ℕ) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have h0 : x = 0 := k.maps_to_zero x
      subst h0
      simpa using hq
    · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have h2 : K * (2 * ∑ i, |x i|) ≤ ∑ i, (x i ^ 2 + (K : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (|x i| - K), sq_abs (x i)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      refine le_of_mul_le_mul_left ?_ hK'
      push_cast
      nlinarith [k x]
  have h3 : Real.exp (K * Fintype.card ν : ℕ) ≤ 3 ^ (K * Fintype.card ν) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc ‖p x * gaussian_kernel Ω s x‖ ≤ Real.exp (∑ i, |x i|) * Real.exp (-(Real.pi * imaginary_quadratic_form_matrix_quadratic_forms Ω x)) := by
        rw [norm_mul, norm_eq_exp_neg_pi_times]
        exact mul_le_mul_of_nonneg_right (hp x) (Real.exp_pos _).le
    _ ≤ Real.exp (K * Fintype.card ν : ℕ) * Real.exp (-(Real.pi / 2 * imaginary_quadratic_form_matrix_quadratic_forms Ω x)) * Real.exp (-∑ i, |x i|) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hq]
    _ ≤ _ := by gcongr

omit [DecidableEq ν] in
theorem good_bound_structure_ackermann_iterate_bounds_3.summable_shifted_product (k : good_bound_structure_ackermann_iterate_bounds_3 K Ω) (hp : exp_growth_bound_matrix_quadratic_forms p) {N : ℕ} (hN : N ≠ 0) (s v : ν → ℝ) :
    Summable fun n : ν → ℤ => p (fun i => v i + N * n i) * gaussian_kernel Ω s fun i => v i + N * n i := by
  have hinj : Function.Injective fun n : ν → ℤ => fun i => (N : ℤ) * n i := fun n n' h =>
    funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.2 hN) (congrFun h i)
  have hs := ((summable_exp_neg_abs_shift_bound v).1.comp_injective hinj).mul_left (3 ^ (K * Fintype.card ν))
  refine Summable.of_norm_bounded hs fun n => (k.product_decay_bound_matrix_quadratic_forms hp s _).trans ?_
  have h1 : Real.exp (-(Real.pi / 2 * imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => v i + N * n i)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (k.nonneg_matrix_quadratic_forms _)))
  simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1) (Real.exp_pos _).le

omit [DecidableEq ν] in
theorem lattice_sum_formula (a : V ν) (p : (ν → ℝ) → ℂ) :
    power_sum_x Ω a p = ∑' l : ν → ℤ, p (fun i => l i + a.1 i) * term Ω a l := by
  unfold power_sum_x theta_series_sum_matrix_quadratic_forms
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun i => a.1 i + ((1 : ℕ) : ℝ) * l i) = fun i => l i + a.1 i := by
    funext i
    rw [Nat.cast_one, one_mul, add_comm]
  have e' : embed_real_to_complex_complex_exponential_fundamentals (fun i => (l i : ℝ) + a.1 i) = prepend_relation a l := by
    funext i
    simp [embed_real_to_complex_complex_exponential_fundamentals, prepend_relation]
  rw [e, mul_left_comm, gaussian_kernel, term, ← complex_exp_add_complex_exponential_fundamentals, e']
  congr 2
  have e'' : (fun i => 2 * (l i : ℂ) + a.1 i) = (2 : ℂ) • prepend_relation a l - embed_real_to_complex_complex_exponential_fundamentals a.1 := by
    funext i
    simp only [prepend_relation, embed_real_to_complex_complex_exponential_fundamentals, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e'', sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ν] in
theorem as_matrix_quadratic_forms (a : V ν) (j : Option ν) : truncation_submodule Ω a j = power_sum_x Ω a fun x => j.elim 1 fun i => (x i : ℂ) := by
  rw [lattice_sum_formula, basis_map_eq_lifted]
  refine tsum_congr fun l => ?_
  cases j <;> simp [prepend_relation]

omit [DecidableEq ν] in
theorem good_bound_structure_ackermann_iterate_bounds_3.product_of_shifted_vectors_bound (k : good_bound_structure_ackermann_iterate_bounds_3 K Ω) (hp : exp_growth_bound_matrix_quadratic_forms p) (a : V ν) {m : ℝ}
    (hm : ∀ l : ν → ℤ, m ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => a.1 i + l i) :
    ‖power_sum_x Ω a p‖ ≤ 12 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) := by
  have h0 : ‖ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2))‖ = 1 := by
    rw [complex_exp_norm_complex_exponential_fundamentals, real_to_complex_dot_product]
    simp
  obtain ⟨hs, ht⟩ := summable_exp_neg_abs_shift_bound a.1
  set C : ℝ := 3 ^ (K * Fintype.card ν) * Real.exp (-(Real.pi / 2 * m)) with hC
  have hb : ‖theta_series_sum_matrix_quadratic_forms 1 Ω a.2 a.1 p‖ ≤ C * ∑' l : ν → ℤ, Real.exp (-∑ i, |a.1 i + l i|) := by
    refine tsum_of_norm_bounded (hs.hasSum.mul_left C) fun l => ?_
    simp only [Nat.cast_one, one_mul]
    refine (k.product_decay_bound_matrix_quadratic_forms hp _ _).trans ?_
    have := hm l
    rw [hC]
    gcongr
  have h4 : (4 : ℝ) ^ Fintype.card ν ≤ 4 ^ (K * Fintype.card ν) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have : IsEmpty ν := ⟨fun i => one_ne_zero (congrFun (k.maps_to_zero 1) i)⟩
      simp
    · exact Nat.le_mul_of_pos_left _ hK
  rw [power_sum_x, norm_mul, h0, one_mul]
  calc _ ≤ C * 4 ^ (K * Fintype.card ν) := hb.trans (mul_le_mul_of_nonneg_left (ht.trans h4) (by positivity))
    _ = _ := by
      rw [hC, show (12 : ℝ) = 3 * 4 by norm_num, mul_pow]
      ring

end matrix_quadratic_forms
