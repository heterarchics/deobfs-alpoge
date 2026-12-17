import Proofs.conjugate_approximation

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem polynomial_eval_bound_exponential_and_computability_lemmas {R : ℂ[X]} {n : ℕ} (hR : R.natDegree < n) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖R.eval (x : ℂ)‖ ≤ (∑ k ∈ Finset.range n, ‖R.coeff k‖) * x ^ (n - 1) := by
  rw [eval_eq_sum_range' hR, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)

theorem conjugate_pair_degree_bound {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hinj : Function.Injective β) (beta_ne_zero : ∀ i, β i ≠ 0) (h_log_height_nonneg_2 : ∀ i, Q i ≠ 0) (hs : 0 < s)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    (hS : ¬eventually_nonneg_dominant β Q) (hL : ¬some_negative_dominant β Q) :
    1 ≤ max_polynomial_degree β Q ∧ ∃ j ∈ dominant_roots_indices β,
      β j ≠ (max_abs_char_root β : ℂ) ∧ (Q j).natDegree = max_polynomial_degree β Q := by
  have hL' : ∀ m, 0 ≤ leading_coeff_dominant_sum β Q m := fun m => not_lt.mp fun h => hL ⟨m, h⟩
  have hnorm : ∀ i ∈ dominant_roots_indices β, ‖β i‖ = max_abs_char_root β :=
    fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun i => ‖β i‖₊
  have h_mem_proof : i0 ∈ dominant_roots_indices β := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold max_abs_char_root
    rw [kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
    exact (coe_nnnorm _).symm
  have hρ : 0 < max_abs_char_root β := by
    rw [← hnorm i0 h_mem_proof]
    exact norm_pos_iff.mpr (beta_ne_zero i0)
  obtain ⟨ring_int_embedding, h_mem_eq_sup, hj0⟩ := Finset.exists_mem_eq_sup (dominant_roots_indices β) ⟨i0, h_mem_proof⟩
    fun i => (Q i).natDegree
  change max_polynomial_degree β Q = (Q ring_int_embedding).natDegree at hj0
  have hle : ∀ i ∈ dominant_roots_indices β, (Q i).natDegree ≤ max_polynomial_degree β Q :=
    fun i hi => Finset.le_sup (f := fun i => (Q i).natDegree) hi
  have he1 : 1 ≤ max_polynomial_degree β Q := by
    by_contra he
    have he0 : max_polynomial_degree β Q = 0 := by omega
    refine hS ⟨0, fun x _ m => ?_⟩
    have h_exp_v_ge_one : dominant_term_real_part β Q x m = leading_coeff_dominant_sum β Q m := by
      unfold dominant_term_real_part leading_coeff_dominant_sum
      rw [he0]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree = 0 := by
        have := hle i hi
        omega
      rw [eq_C_of_natDegree_eq_zero hdi, eval_C, coeff_C_zero]
    rw [h_exp_v_ge_one]
    exact hL' m
  refine ⟨he1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have htop : ∀ i ∈ dominant_roots_indices β, (Q i).natDegree = max_polynomial_degree β Q →
      β i = (max_abs_char_root β : ℂ) := fun i hi hd => by
    by_contra h
    exact hcon i hi h hd
  have h_beta_embedding : β ring_int_embedding = (max_abs_char_root β : ℂ) := htop ring_int_embedding h_mem_eq_sup hj0.symm
  have ideal_restriction_norm_bound : ∀ i ∈ (dominant_roots_indices β).erase ring_int_embedding, (Q i).natDegree < max_polynomial_degree β Q := by
    intro i hi
    obtain ⟨kernel_nonzero, zmod_divide_by_p⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i zmod_divide_by_p) fun hd => kernel_nonzero (hinj ((htop i zmod_divide_by_p hd).trans h_beta_embedding.symm))
  obtain ⟨j, hj, h_good_pair⟩ := hconj ring_int_embedding
  have hypothesis_j : j = ring_int_embedding := hinj (by rw [hj, h_beta_embedding, Complex.conj_ofReal])
  rw [hypothesis_j] at h_good_pair
  obtain ⟨c, hc⟩ : ∃ c, (Q ring_int_embedding).coeff (max_polynomial_degree β Q) = c := ⟨_, rfl⟩
  have re_c_eq_c : (c.re : ℂ) = c := by
    rw [← Complex.conj_eq_iff_re, ← hc]
    have := congrArg (fun P => P.coeff (max_polynomial_degree β Q)) h_good_pair
    simp only [coeff_map] at this
    exact this.symm
  have hc0 : c ≠ 0 := by
    rw [← hc, hj0]
    exact leadingCoeff_ne_zero.mpr (h_log_height_nonneg_2 ring_int_embedding)
  have hlead : ∀ m, leading_coeff_dominant_sum β Q m = c.re * max_abs_char_root β ^ m := by
    intro m
    unfold leading_coeff_dominant_sum
    rw [← Finset.add_sum_erase _ _ h_mem_eq_sup,
      Finset.sum_eq_zero fun i hi => by rw [coeff_eq_zero_of_natDegree_lt (ideal_restriction_norm_bound i hi), zero_mul],
      add_zero, h_beta_embedding, hc, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have h_result_4 : 0 < c.re := by
    have h0 := hL' 0
    rw [hlead, pow_zero, mul_one] at h0
    refine lt_of_le_of_ne h0 fun h => hc0 ?_
    rw [← re_c_eq_c, ← h, Complex.ofReal_zero]
  apply hS
  obtain ⟨R, hR⟩ : ∃ R, (Q ring_int_embedding).eraseLead = R := ⟨_, rfl⟩
  have h_sign_order_bounds : R.natDegree < max_polynomial_degree β Q := by
    have := eraseLead_natDegree_le (Q ring_int_embedding)
    rw [hR] at this
    omega
  have h_coeff_ne_zero_6 : Q ring_int_embedding = R + C c * X ^ max_polynomial_degree β Q := by
    have := eraseLead_add_C_mul_X_pow (Q ring_int_embedding)
    rw [hR, leadingCoeff, ← hj0, hc] at this
    exact this.symm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ k ∈ Finset.range (max_polynomial_degree β Q), ‖R.coeff k‖) +
      ∑ i ∈ (dominant_roots_indices β).erase ring_int_embedding,
        ∑ k ∈ Finset.range (max_polynomial_degree β Q), ‖(Q i).coeff k‖ := ⟨_, rfl⟩
  refine ⟨max 1 (M / c.re), fun x hx m => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have h_extra_42 : M ≤ x * c.re := (div_le_iff₀ h_result_4).mp ((le_max_right _ _).trans hx)
  have rho_le_bound : ∀ i ∈ dominant_roots_indices β, ‖β i ^ m‖ = max_abs_char_root β ^ m :=
    fun i hi => by rw [norm_pow, hnorm i hi]
  have hsum : ∑ i ∈ dominant_roots_indices β, (Q i).eval (x : ℂ) * β i ^ m =
      ((x ^ max_polynomial_degree β Q * max_abs_char_root β ^ m : ℝ) : ℂ) * c +
        (R.eval (x : ℂ) * β ring_int_embedding ^ m +
          ∑ i ∈ (dominant_roots_indices β).erase ring_int_embedding, (Q i).eval (x : ℂ) * β i ^ m) := by
    rw [← Finset.add_sum_erase _ _ h_mem_eq_sup, h_coeff_ne_zero_6, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      h_beta_embedding]
    push_cast
    ring
  have hw : ‖R.eval (x : ℂ) * β ring_int_embedding ^ m +
      ∑ i ∈ (dominant_roots_indices β).erase ring_int_embedding, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        M * x ^ (max_polynomial_degree β Q - 1) * max_abs_char_root β ^ m := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖R.eval (x : ℂ) * β ring_int_embedding ^ m‖ ≤ (∑ k ∈ Finset.range (max_polynomial_degree β Q),
        ‖R.coeff k‖) * x ^ (max_polynomial_degree β Q - 1) * max_abs_char_root β ^ m := by
      rw [norm_mul, rho_le_bound ring_int_embedding h_mem_eq_sup]
      exact mul_le_mul_of_nonneg_right (polynomial_eval_bound_exponential_and_computability_lemmas h_sign_order_bounds hx1)
        (pow_nonneg hρ.le _)
    have h2 : ‖∑ i ∈ (dominant_roots_indices β).erase ring_int_embedding, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        (∑ i ∈ (dominant_roots_indices β).erase ring_int_embedding, ∑ k ∈ Finset.range (max_polynomial_degree β Q),
          ‖(Q i).coeff k‖) * x ^ (max_polynomial_degree β Q - 1) * max_abs_char_root β ^ m := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, rho_le_bound i (Finset.mem_of_mem_erase hi)]
      exact mul_le_mul_of_nonneg_right
        (polynomial_eval_bound_exponential_and_computability_lemmas (ideal_restriction_norm_bound i hi) hx1) (pow_nonneg hρ.le _)
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by rw [hM]; ring
  unfold dominant_term_real_part
  rw [hsum, Complex.add_re, Complex.re_ofReal_mul]
  have hasFDeriv_re_of_hasDerivAt := (abs_le.mp (Complex.abs_re_le_norm (R.eval (x : ℂ) * β ring_int_embedding ^ m +
    ∑ i ∈ (dominant_roots_indices β).erase ring_int_embedding, (Q i).eval (x : ℂ) * β i ^ m))).1
  have house_pow_le_pow_house : x ^ max_polynomial_degree β Q = x ^ (max_polynomial_degree β Q - 1) * x :=
    (pow_sub_one_mul (by omega) x).symm
  have H_product_rule : 0 ≤ x ^ (max_polynomial_degree β Q - 1) * max_abs_char_root β ^ m * (x * c.re - M) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ.le _))
      (sub_nonneg.mpr h_extra_42)
  rw [house_pow_le_pow_house]
  nlinarith [hasFDeriv_re_of_hasDerivAt, hw, H_product_rule]

theorem canonical_complex_approximation_degree_bound (hcan : complex_approximation_degree_and_conjugate_bound) : existence_of_nontrivial_max_degree_index := by
  intro k H a u hu r hr s β Q group_convolution_form hs hS hL
  exact conjugate_pair_degree_bound group_convolution_form.1 group_convolution_form.2.1 group_convolution_form.2.2.1 hs
    (hcan k H a u hu r hr s β Q group_convolution_form).2.2 hS hL

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
