import Proofs.analytic_equiv_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Metric

namespace finsupp_option_eval_helpers

variable {d : Type}

def real_span_lie (m : Option d →₀ ℕ) : d →₀ ℕ := Finsupp.comapDomain some m (Option.some_injective d).injOn

theorem finsupp_option_to_finsupp_apply (m : Option d →₀ ℕ) (i : d) : real_span_lie m i = m (some i) := by
  simp [real_span_lie, Finsupp.comapDomain_apply]

theorem mv_polynomial_eval_expansion_finsupp_option_eval_helpers [Fintype d] (p : MvPolynomial d ℤ) (x : d → ℂ) :
    MvPolynomial.eval x (int_to_complex_polynomial p) = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℂ) * ∏ i, x i ^ m i := by
  rw [int_to_complex_polynomial, MvPolynomial.eval_eq', MvPolynomial.support_map_of_injective _ (RingHom.injective_int _)]
  simp [MvPolynomial.coeff_map]

theorem eval_int_cast_commutes_finsupp_option_eval_helpers [Fintype d] (p : MvPolynomial d ℤ) (a : d → ℤ) :
    MvPolynomial.eval (fun i => (a i : ℂ)) (int_to_complex_polynomial p) = ((MvPolynomial.eval a p : ℤ) : ℂ) := by
  rw [mv_polynomial_eval_expansion_finsupp_option_eval_helpers, MvPolynomial.eval_eq']
  push_cast
  rfl

theorem nonvanishing_near_integer_point [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ) (hX : 2 ≤ X) (hS : size_bound_class X h) (h0 : h ≠ 0) :
    ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
      ‖z‖ ≤ Real.exp (-X ^ 3) → MvPolynomial.eval (fun i => Option.elim i z y) (int_to_complex_polynomial h) ≠ 0 := by
  classical
  obtain ⟨total_coeff_degree, hsum⟩ := hS
  set S := h.support with h_s_def_3
  have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun e => h0 (MvPolynomial.support_eq_empty.1 e))
  set kappa_injective := S.inf' hSn (fun m => m none) with transition_matrix_existence
  obtain ⟨m0, h_mem_eq_inf, hm0⟩ := Finset.exists_mem_eq_inf' hSn (fun m => m none)
  set S0 := S.filter (fun m => m none = kappa_injective) with hS0
  have m0_in_s0 : m0 ∈ S0 := Finset.mem_filter.2 ⟨h_mem_eq_inf, hm0.symm⟩
  set J : MvPolynomial d ℤ := ∑ m ∈ S0, MvPolynomial.monomial (real_span_lie m) (h.coeff m) with left_kernel_of_one_minus_eps
  have h_injective_9 : ∀ m ∈ S0, ∀ m' ∈ S0, real_span_lie m = real_span_lie m' → m = m' := by
    intro m hm m' hm' e
    ext i
    cases i with
    | none => rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]
    | some i =>
      have := DFunLike.congr_fun e i
      rwa [finsupp_option_to_finsupp_apply, finsupp_option_to_finsupp_apply] at this
  have height_sum_bound_6 : J.coeff (real_span_lie m0) = h.coeff m0 := by
    rw [left_kernel_of_one_minus_eps, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m hm kernel_nonzero
      rw [if_neg]
      intro e
      exact kernel_nonzero (h_injective_9 m hm m0 m0_in_s0 e)
    · intro hn
      exact absurd m0_in_s0 hn
  have j_squared_eq_neg_one : J ≠ 0 := by
    intro e
    have k := height_sum_bound_6
    rw [e, MvPolynomial.coeff_zero] at k
    exact (MvPolynomial.mem_support_iff.1 h_mem_eq_inf) k.symm
  set N := ⌊X⌋₊ with hN
  have term_vespqb : h.totalDegree ≤ N := Nat.le_floor total_coeff_degree
  have h_degree_bound_16 : ∀ m ∈ S, ∑ i : d, m (some i) ≤ N := by
    intro m hm
    have k := MvPolynomial.le_totalDegree hm
    have matrix_left_inverse : ∑ i : d, m (some i) ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
      omega
    exact matrix_left_inverse.trans ((le_of_eq_of_le (by rfl) k).trans term_vespqb)
  have h_degree_bound_53 : ∀ i, J.degreeOf i < ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)).card := by
    intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have pfaffian_as_determinant_of_submatrix := MvPolynomial.support_sum hs
    rw [Finset.mem_biUnion] at pfaffian_as_determinant_of_submatrix
    obtain ⟨m, hm, P_holds_for_algebra_map⟩ := pfaffian_as_determinant_of_submatrix
    have := MvPolynomial.support_monomial_subset P_holds_for_algebra_map
    rw [Finset.mem_singleton] at this
    subst this
    rw [finsupp_option_to_finsupp_apply]
    have k := h_degree_bound_16 m (Finset.mem_filter.1 hm).1
    exact (Finset.single_le_sum (f := fun i : d => m (some i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans k
  obtain ⟨a, ha, a_sq_le_j⟩ : ∃ a : d → ℤ, (∀ i, a i ∈ (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)) ∧
      MvPolynomial.eval a J ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact j_squared_eq_neg_one (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset J _ h_degree_bound_53 hc)
  have coeff_abs_le_x : ∀ i, |(a i : ℝ)| ≤ X := by
    intro i
    obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (ha i)
    rw [← e, Finset.mem_range] at *
    have : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hn
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact this.trans (Nat.floor_le (by linarith))
  set embed_right_real : d → ℂ := fun i => (a i : ℂ) with intertwining_structured_decomposition_partition_2
  have eval_norm_ge_one : 1 ≤ ‖MvPolynomial.eval embed_right_real (int_to_complex_polynomial J)‖ := by
    rw [intertwining_structured_decomposition_partition_2, eval_int_cast_commutes_finsupp_option_eval_helpers, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs a_sq_le_j
  have hcont : Continuous fun y : d → ℂ => MvPolynomial.eval y (int_to_complex_polynomial J) := MvPolynomial.continuous_eval _
  obtain ⟨δ, hδ, h_delta_prime_bound⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := embed_right_real)) (1 / 2) (by norm_num)
  refine ⟨a, min δ 1, lt_min hδ one_pos, coeff_abs_le_x, fun y hy z norm_nonneg_z hz => ?_⟩
  have h_dist_lt_delta : dist y embed_right_real < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : dist y embed_right_real < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have h_eval_norm_lower : 1 / 2 ≤ ‖MvPolynomial.eval y (int_to_complex_polynomial J)‖ := by
    have k := h_delta_prime_bound h_dist_lt_delta
    rw [dist_eq_norm] at k
    have matrix_left_inverse := norm_sub_norm_le (MvPolynomial.eval embed_right_real (int_to_complex_polynomial J)) (MvPolynomial.eval y (int_to_complex_polynomial J))
    rw [norm_sub_rev] at matrix_left_inverse
    linarith
  have hyb : ∀ i, ‖y i‖ ≤ Real.exp X := by
    intro i
    have matrix_right_inverse : ‖y i - embed_right_real i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (y - embed_right_real) i) (by rwa [← dist_eq_norm])
    have matrix_left_inverse : ‖embed_right_real i‖ ≤ X := by
      rw [intertwining_structured_decomposition_partition_2]
      simp only [Complex.norm_intCast]
      exact coeff_abs_le_x i
    have unit_shift_lemma : ‖y i‖ ≤ ‖y i - embed_right_real i‖ + ‖embed_right_real i‖ := by
      have := norm_add_le (y i - embed_right_real i) (embed_right_real i)
      rwa [sub_add_cancel] at this
    have pair_four_eq_neg_2 := Real.add_one_le_exp X
    linarith
  have coordinate_satisfies_H : ‖z‖ ≤ 1 := hz.trans (by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ X ^ 3 := pow_nonneg (by linarith) 3
    linarith)
  set F : (Option d →₀ ℕ) → ℂ := fun m => ((h.coeff m : ℤ) : ℂ) * (z ^ m none * ∏ i, y i ^ m (some i)) with hF
  have fourier_parity : MvPolynomial.eval (fun i => Option.elim i z y) (int_to_complex_polynomial h) = ∑ m ∈ S, F m := by
    rw [mv_polynomial_eval_expansion_finsupp_option_eval_helpers]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, Fintype.prod_option]
    simp
  have j_le_exp_t : MvPolynomial.eval y (int_to_complex_polynomial J) = ∑ m ∈ S0, ((h.coeff m : ℤ) : ℂ) * ∏ i, y i ^ m (some i) := by
    rw [left_kernel_of_one_minus_eps, int_to_complex_polynomial, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [finsupp_option_to_finsupp_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m => m none = kappa_injective) F).symm
  set T := ∑ m ∈ S.filter (fun m => ¬ m none = kappa_injective), F m with hT
  have hE : MvPolynomial.eval (fun i => Option.elim i z y) (int_to_complex_polynomial h) = z ^ kappa_injective * MvPolynomial.eval y (int_to_complex_polynomial J) + T := by
    rw [fourier_parity, hsplit, j_le_exp_t, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hF]
    rw [(Finset.mem_filter.1 hm).2]
    ring
  set B : ℝ := Real.exp X ^ N with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hT : ‖T‖ ≤ ‖z‖ ^ (kappa_injective + 1) * B * Real.exp X := by
    rw [hT]
    refine (norm_sum_le _ _).trans ?_
    have k : ∀ m ∈ S.filter (fun m => ¬ m none = kappa_injective), ‖F m‖ ≤ |((h.coeff m : ℤ) : ℝ)| * (‖z‖ ^ (kappa_injective + 1) * B) := by
      intro m hm
      obtain ⟨h_mem_filter_5, kernel_nonzero⟩ := Finset.mem_filter.1 hm
      have independent_on_Z : kappa_injective ≤ m none := Finset.inf'_le _ h_mem_filter_5
      have hgt : kappa_injective + 1 ≤ m none := by omega
      rw [hF, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) coordinate_satisfies_H hgt) ?_ (by positivity) (by positivity)
      calc ∏ i, ‖y i ^ m (some i)‖ = ∏ i, ‖y i‖ ^ m (some i) := by simp [norm_pow]
        _ ≤ ∏ i, Real.exp X ^ m (some i) := by
          gcongr with i
          exact hyb i
        _ = Real.exp X ^ ∑ i, m (some i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B := pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (h_degree_bound_16 m h_mem_filter_5)
    refine (Finset.sum_le_sum k).trans ?_
    rw [← Finset.sum_mul]
    have matrix_left_inverse : ∑ m ∈ S.filter (fun m => ¬ m none = kappa_injective), |((h.coeff m : ℤ) : ℝ)| ≤ Real.exp X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hsum
    calc (∑ m ∈ S.filter (fun m => ¬ m none = kappa_injective), |((h.coeff m : ℤ) : ℝ)|) * (‖z‖ ^ (kappa_injective + 1) * B)
        ≤ Real.exp X * (‖z‖ ^ (kappa_injective + 1) * B) := mul_le_mul_of_nonneg_right matrix_left_inverse (by positivity)
      _ = ‖z‖ ^ (kappa_injective + 1) * B * Real.exp X := by ring
  have h_j_bound_2 : ‖z‖ * B * Real.exp X < 1 / 2 := by
    have matrix_right_inverse : B ≤ Real.exp (X * X) := by
      rw [hB, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      nlinarith
    have matrix_left_inverse : ‖z‖ * B * Real.exp X ≤ Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz matrix_right_inverse (by positivity) (by positivity)) (by positivity)
    have unit_shift_lemma : Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X ≤ Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg X, mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by positivity : (0 : ℝ) ≤ X ^ 2 + X + 1)]
    have pair_four_eq_neg_2 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  rw [hE]
  intro e
  have matrix_right_inverse : ‖z ^ kappa_injective * MvPolynomial.eval y (int_to_complex_polynomial J)‖ = ‖T‖ := by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, norm_pow] at matrix_right_inverse
  have h_z_pow_eq : 0 < ‖z‖ ^ kappa_injective := pow_pos (norm_pos_iff.2 norm_nonneg_z) _
  have matrix_left_inverse : ‖z‖ ^ kappa_injective * (1 / 2) ≤ ‖z‖ ^ kappa_injective * ‖MvPolynomial.eval y (int_to_complex_polynomial J)‖ :=
    mul_le_mul_of_nonneg_left h_eval_norm_lower h_z_pow_eq.le
  have unit_shift_lemma : ‖z‖ ^ (kappa_injective + 1) * B * Real.exp X = ‖z‖ ^ kappa_injective * (‖z‖ * B * Real.exp X) := by ring
  have pair_four_eq_neg_2 : ‖z‖ ^ kappa_injective * (‖z‖ * B * Real.exp X) < ‖z‖ ^ kappa_injective * (1 / 2) := mul_lt_mul_of_pos_left h_j_bound_2 h_z_pow_eq
  linarith


end finsupp_option_eval_helpers

theorem main_nonvanishing_result : nonvanishing_near_point_number_theoretic_transfer := fun d _ h X hX hS h0 => finsupp_option_eval_helpers.nonvanishing_near_integer_point h X hX hS h0

end matrix_quadratic_form_bounds.number_theoretic_transfer
