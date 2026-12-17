import Proofs.tower_complexity_bounds
import Proofs.matrix_frame_lower_bound
import Proofs.conj_matrix_decomposition

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ}

private theorem exponential_decay_bound_matrix_quadratic_forms_2 (g n : ℕ) {C : ℕ} (hM : 2 * (2 * n).factorial * C ≤ M) (M₀ : (0 : ℝ) < M) :
    C * Real.exp (-((g + 2) * M)) ≤ 1 / 2 * (1 / M ^ 2) ^ n := by
  have f₀ : (0 : ℝ) < (2 * n).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h₁ := (div_le_iff₀ f₀).1 (Real.pow_div_factorial_le_exp M M₀.le (2 * n))
  have h₂ : (2 * (2 * n).factorial * C : ℝ) ≤ Real.exp M :=
    le_trans (by exact_mod_cast hM.trans M.le_succ) (Real.add_one_le_exp (M : ℝ))
  have h₃ : Real.exp M * Real.exp M ≤ Real.exp ((g + 2) * M) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg g.cast_nonneg M₀.le]
  rw [Real.exp_neg, one_div (_ ^ 2), inv_pow, ← pow_mul, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h₁ C.cast_nonneg, mul_le_mul_of_nonneg_left h₂ (Real.exp_pos M).le]

theorem frame_existence_bound_matrix_quadratic_forms (hM : complexity_bound_a g ≤ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : hermite_reduction_conditions Ω) :
    ∃ f : Frame g M, 1 / 2 * (1 / M ^ 2) ^ triangular_number_plus_one g *
      Real.exp (-(4 * Real.pi * triangular_number_plus_one g * g ^ 2 / M ^ 2 * trace_imaginary Ω)) ≤ ‖determinant_of_option_matrix Ω fun i => scaled_y0 (f i)‖ := by
  let y : Option (upper_triangle_indices g) → Fin g → ℝ := fun s => s.elim 0 fun p => Pi.single p.1.1 1 + Pi.single p.1.2 1
  let m : Option (upper_triangle_indices g) → Fin g → ℤ := fun s => s.elim 0 fun p => Pi.single p.1.1 1 + Pi.single p.1.2 1
  have hm : ∀ k i, (m k i : ℝ) = y k i ∧ |y k i| ≤ 2 := by
    rintro (_ | k) i
    · simp [m, y]
    · simp only [m, y, Option.elim, Pi.add_apply, Pi.single_apply]
      split_ifs <;> norm_num
  let n := Fintype.card (Option (upper_triangle_indices g))
  let d := ‖(of fun s t => pair_product_from_option t (y s)).det‖
  have hn : triangular_number_plus_one g = n := by simp only [n, triangular_number_plus_one, Fintype.card_option, card_symm_pairs]
  have hd : 1 ≤ d := by
    let Z : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℤ :=
      of fun s t => t.elim 1 fun p => m s p.1.1 * m s p.1.2
    have e : (of fun s t => pair_product_from_option t (y s)).det = Z.det := by
      rw [Int.cast_det]
      congr 1
      ext s (_ | t) <;> simp [Z, pair_product_from_option, ← fun i => (hm s i).1]
    have z : Z.det ≠ 0 := fun z => matrix_determinant_nonzero_matrix_quadratic_forms g (by rw [e, z, Int.cast_zero])
    rw [show d = _ from congrArg norm e, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs z
  rw [complexity_bound_a, hn] at hM
  have M₁ : def_factorial_power_bound g ≤ M := le_of_add_le_left hM
  have M₂ : (2 : ℝ) ≤ M := by
    refine Nat.ofNat_le_cast.2 (le_trans ?_ M₁)
    exact (Nat.le_self_pow (by omega) 2).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have M₃ := exponential_decay_bound_matrix_quadratic_forms_2 g n (le_of_add_le_right hM) (by linarith)
  push_cast at M₃
  have M₀ : (0 : ℝ) < M := by linarith
  have := NeZero.mk (Nat.cast_pos.1 M₀).ne'
  rw [hn]
  let v : Option (upper_triangle_indices g) → Fin g → ℝ := fun k i => y k i / M
  have ratio_le_sum_cross : ∀ k i, |v k i| ≤ 2 / M := fun k i => by
    rw [abs_div, abs_of_pos M₀]
    exact div_le_div_of_nonneg_right (hm k i).2 M₀.le
  choose c hc hc' using fun k => matrix_coefficient_decomposition_matrix_quadratic_forms (NeZero.ne M) 0 (m k)
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, fun k i => (hm k i).1] at hc'
  let A : Matrix (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (Option (upper_triangle_indices g)) ℂ := of fun b j => matrix_entry_with_option Ω (scaled_y0 b) j
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Option (upper_triangle_indices g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M => ‖(A.submatrix I id).det‖
  let γ := fun k => gaussian_kernel Ω 0 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => complex_exp_ne_zero_complex_exponential_fundamentals _
  let B : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ := of fun k j => (of c * A) k j / γ k
  let S : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ := of fun k j => pair_product_from_option j (v k)
  have hS : d * (1 / M ^ 2) ^ n ≤ ‖S.det‖ := by
    have e := det_mul_row (fun j : Option (upper_triangle_indices g) => j.elim (1 : ℂ) fun _ => 1 / M ^ 2)
      (of fun s t => pair_product_from_option t (y s))
    rw [show S = _ from ?_, e, norm_mul, mul_comm, norm_prod]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [show n = Finset.univ.card from rfl, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
      rintro (_ | j) -
      · simpa using inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      · simp
    · ext k (_ | j)
      · simp [S, pair_product_from_option]
      · simp only [S, v, pair_product_from_option, of_apply, Option.elim]
        push_cast
        ring
  have hB := det_continuity_bound (A := S) (B := B) (δ := Real.exp (-((g + 2) * M))) (fun k j => by
      obtain _ | j := j
      · simp [S, pair_product_from_option]
      · have le := fun i => (ratio_le_sum_cross k i).trans ((div_le_one M₀).2 M₂)
        simpa [S, pair_product_from_option] using (mul_le_of_le_one_left (abs_nonneg _) (le j.1.1)).trans (le j.1.2))
    (fun k j => by
      have e := h.truncated_theta_approximates_polynomial_times_theta M₁ (ratio_le_sum_cross k) (option_element_satisfies_exp_growth_bound j) 0
      rw [← hc' k Ω _ _ h.gen_set_at_j (option_element_satisfies_exp_growth_bound j)] at e
      simp only [B, S, A, of_apply, mul_apply, matrix_entry_with_option]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hB' : 1 / 2 * (1 / M ^ 2) ^ n ≤ ‖B.det‖ := by
    have e := norm_sub_norm_le S.det B.det
    rw [norm_sub_rev] at e
    rw [← mul_assoc] at hB
    linarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (1 / M ^ 2) ^ n) hd]
  have hγ : Real.exp (-(4 * Real.pi * n * g ^ 2 / M ^ 2 * trace_imaginary Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, norm_eq_exp_neg_pi_times, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.quadratic_form_upper_bound_matrix_quadratic_forms (ratio_le_sum_cross k)) Real.pi_pos.le))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := det_product_bound (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul, mul_comm] at le
  exact ⟨I, (mul_le_mul hB' hγ (Real.exp_pos _).le (norm_nonneg _)).trans le⟩

end matrix_quadratic_forms_2
