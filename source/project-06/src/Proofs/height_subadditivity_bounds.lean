import Proofs.height_power_bound

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial IntermediateField Module
open height_bound_transcendence (algebraic_closure_Q_galois_stabilizer_arithmetic)

namespace height_subadditivity_bounds
variable {F : Type} [Field F] [NumberField F]

theorem height_subadditive_addition (x y : F) : diophantine_approximation_height_bounds.ht (x + y) ≤ 1 + diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank F] at h
  have h2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F :=
    mul_le_of_le_one_right hd.le (by linarith [Real.log_two_lt_d9])
  unfold diophantine_approximation_height_bounds.ht
  rw [add_assoc, ← add_div, add_div' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

theorem height_subadditive_multiplication (x y : F) : diophantine_approximation_height_bounds.ht (x * y) ≤ diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  unfold diophantine_approximation_height_bounds.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem height_nat_le_n_height_bound_transcendence (e : ℕ) : diophantine_approximation_height_bounds.ht (e : F) ≤ Real.log e := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range e) fun _ => 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero, totalWeight_eq_finrank F] at h
  unfold diophantine_approximation_height_bounds.ht
  rw [div_le_iff₀ hd, mul_comm]
  exact h

theorem height_int_bound {n : ℤ} (hn : n ≠ 0) : diophantine_approximation_height_bounds.ht (n : F) ≤ Real.log (max 1 (house (n : ℚ))) := by
  have h : diophantine_approximation_height_bounds.ht (n : F) = diophantine_approximation_height_bounds.ht (n.natAbs : F) := by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      unfold diophantine_approximation_height_bounds.ht
      rw [Height.logHeight₁_neg]
  rw [h, house_intCast]
  refine (height_nat_le_n_height_bound_transcendence _).trans (Real.log_le_log (by exact_mod_cast Int.natAbs_pos.2 hn) (le_max_of_le_right ?_))
  rw [Nat.cast_natAbs]

theorem power_inequality_with_log {X Y : ℝ} (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    2 * (X ^ 20 * Y) + 2 * X ^ 3 + X + 2 + 3 * (X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1)) ≤ X ^ 200 * Y := by
  have h1 : 1 ≤ X := by linarith
  have power_2 : ∀ i : ℕ, i ≤ 190 → X ^ i ≤ X ^ 190 * Y := fun i hi =>
    (pow_le_pow_right₀ h1 hi).trans (le_mul_of_one_le_right (by positivity) hY)
  have a : X ^ 20 * Y ≤ X ^ 190 * Y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) (by linarith)
  have b : 2 ^ 10 * (X ^ 190 * Y) ≤ X ^ 10 * (X ^ 190 * Y) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX 10) (by positivity)
  have c : X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1) = X ^ 190 * Y + X ^ 170 + X ^ 150 := by ring
  have d : X ^ 200 * Y = X ^ 10 * (X ^ 190 * Y) := by ring
  have e := power_2 1 (by norm_num)
  rw [pow_one] at e
  rw [c, d]
  linarith [power_2 3 (by norm_num), power_2 170 (by norm_num), power_2 150 (by norm_num)]

end height_subadditivity_bounds

open height_subadditivity_bounds in
theorem combined_module_and_polynomial_height_bound : height_subadditivity_bounds := by
  intro hS hF hP δ H f Ω _ _ x y hf hgen hg
  obtain ⟨M, C₀, κ, a₀, hκ, ha₀, log_height_upper_bound_height_bounds_and_monotonicity, ht, hM, h_sum_bound_8, -⟩ := hS δ ℚ (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)
    (MvPolynomial.map (Int.castRingHom ℚ) f) H Ω x y
    ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hf.1)
    (fun m => by
      rw [MvPolynomial.coeff_map]
      exact ((height_power_inequalities.height_bound_iff_power_of_two _ H).2 (hf.2 m)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])))
    (by rwa [MvPolynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom algebraic_closure_Q_galois_stabilizer_arithmetic)])
  obtain ⟨M', C₁, b, hb, ht', hM', homogeneous_lift_valuation_coefficient_matrix_encoding⟩ := hF δ _ M Ω C₀ _ hM h_sum_bound_8
  obtain ⟨E, _, _, i, A, B, Q, u, hu, hQ, h_span_leq_q, e₁, e₂⟩ := hP δ _ M' Ω C₁ _ hM' homogeneous_lift_valuation_coefficient_matrix_encoding hg
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (a₀ : ℚ) = n := ⟨Rat.ringOfIntegersEquiv a₀, (Rat.ringOfIntegersEquiv_apply_coe a₀).symm⟩
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := fun h => ha₀ (RingOfIntegers.coe_eq_zero_iff.1 (hn.trans (by rw [h, Int.cast_zero])))
  simp only [finrank_self, Nat.cast_one, mul_one] at log_height_upper_bound_height_bounds_and_monotonicity h_span_leq_q
  rw [hn] at log_height_upper_bound_height_bounds_and_monotonicity e₂
  rw [map_intCast, map_intCast] at e₂
  have corollary_Q : C₀.t - b ≠ 0 := fun h => C₀.transcendental (by
    rw [sub_eq_zero.1 h]; exact isAlgebraic_natCast b)
  have e₀ : (x - κ * y - b) * C₁.t = 1 := by rw [ht', ← ht]; exact mul_inv_cancel₀ corollary_Q
  have h_poly_coeff_nonneg : A ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero, map_zero, mul_eq_zero, ht', inv_eq_zero] at e₁
    have alg : IsAlgebraic algebraic_closure_Q_galois_stabilizer_arithmetic u := ⟨Q.map i, (Polynomial.map_ne_zero_iff i.injective).2 hQ, e₁.resolve_left corollary_Q⟩
    have := isAlgebraic_adjoin_simple alg.isIntegral
    exact hgen.2.1 (IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (R := algebraic_closure_Q_galois_stabilizer_arithmetic) (⟨x, hu ▸ mem_top⟩ : algebraic_closure_Q_galois_stabilizer_arithmetic⟮u⟯)))
  generalize hX : (δ : ℝ) + 2 = Z at log_height_upper_bound_height_bounds_and_monotonicity h_span_leq_q ⊢
  generalize hY : (H : ℝ) + 1 = Y at log_height_upper_bound_height_bounds_and_monotonicity h_span_leq_q ⊢
  obtain ⟨dA, sc_from_ack_two⟩ := h_span_leq_q A (by simp)
  obtain ⟨d_a_param, filter_bilinear_form_step⟩ := h_span_leq_q B (by simp)
  obtain ⟨weighted_sum_with_log_term, sQ⟩ := h_span_leq_q Q (by simp)
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hZ2 : 2 ≤ Z := by linarith
  have h_r_bound_le_qy : 1 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have num := power_inequality_with_log hZ2 h_r_bound_le_qy
  have snoc_extend := (height_int_bound (F := E) quadratic_form_real_part_nonnegativity).trans log_height_upper_bound_height_bounds_and_monotonicity
  have eval_sum_poly : diophantine_approximation_height_bounds.ht (b : E) ≤ 2 * Z ^ 3 := by
    have h₁ : (b : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast hb
    have h₂ : (δ : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hδ (by linarith) 3
    linarith [height_nat_le_n_height_bound_transcendence (F := E) b, Real.log_le_self (Nat.cast_nonneg (α := ℝ) b)]
  have h_height_bound_6 : diophantine_approximation_height_bounds.ht (κ : E) ≤ Z := by
    have h₁ : (κ : ℝ) ≤ δ := by exact_mod_cast hκ
    linarith [height_nat_le_n_height_bound_transcendence (F := E) κ, Real.log_le_self (Nat.cast_nonneg (α := ℝ) κ)]
  have p₁ : (0 : ℝ) ≤ Z ^ 20 * Y := by positivity
  have p₂ : (0 : ℝ) ≤ Z ^ 3 := by positivity
  have p₃ : (0 : ℝ) ≤ Z ^ 150 * (Z ^ 20 * (Z ^ 20 * Y + 1) + 1) := by
    positivity
  refine ⟨E, inferInstance, inferInstance, i, C ((n : E) * b) * A + C (n : E) * Q + C (κ : E) * B, B, C (n : E) * A, u,
    hu, mul_ne_zero (C_ne_zero.2 (Int.cast_ne_zero.2 quadratic_form_real_part_nonnegativity)) h_poly_coeff_nonneg, fun P hP => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · refine ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans dA)
        ((natDegree_C_mul_le _ _).trans weighted_sum_with_log_term)) ((natDegree_C_mul_le _ _).trans d_a_param), fun k => ?_⟩
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
      linarith [height_subadditive_addition ((n : E) * b * A.coeff k + n * Q.coeff k) (κ * B.coeff k),
        height_subadditive_addition ((n : E) * b * A.coeff k) (n * Q.coeff k), height_subadditive_multiplication ((n : E) * b) (A.coeff k),
        height_subadditive_multiplication (n : E) b, height_subadditive_multiplication (n : E) (Q.coeff k), height_subadditive_multiplication (κ : E) (B.coeff k), sc_from_ack_two k, filter_bilinear_form_step k, sQ k]
    · exact ⟨d_a_param, fun k => by linarith [filter_bilinear_form_step k]⟩
    · refine ⟨(natDegree_C_mul_le _ _).trans dA, fun k => ?_⟩
      rw [coeff_C_mul]
      linarith [height_subadditive_multiplication (n : E) (A.coeff k), sc_from_ack_two k]
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, aeval_C, map_intCast, map_natCast,
      Polynomial.map_intCast, Polynomial.map_natCast]
    rw [← e₁, ← e₂]
    linear_combination ((n : Ω) * aeval u (Q.map i)) * e₀
  · simp only [Polynomial.map_mul, map_C, map_mul, aeval_C, map_intCast, Polynomial.map_intCast]
    rw [← e₁, ← e₂]
    ring

end bounded_height_framework.irreducibility_height_bounds
