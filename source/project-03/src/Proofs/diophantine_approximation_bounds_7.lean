module
public import Proofs.coprime_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

theorem monotone_diophantine_approximation_bounds_3 {a b : ℤ} (h : |a| ≤ |b|) : negation_vector a ≤ negation_vector b := by
  unfold negation_vector
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem valuation_dvd_le {c : ℕ} {y : ℤ} (hy : y ≠ 0) (h : c ∣ y.natAbs) : negation_vector (c : ℤ) ≤ negation_vector y := by
  apply monotone_diophantine_approximation_bounds_3
  rw [Nat.abs_cast, ← Int.natCast_natAbs]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hy) h

theorem adjusted_exponent_at_least_one {r v : ℕ} (hr : 1 ≤ r) (boolean_component_weight : 1 ≤ v) : 1 ≤ adjusted_exponent_diophantine_approximation_bounds_3 r v := by
  unfold adjusted_exponent_diophantine_approximation_bounds_3 threshold_divisor
  split_ifs with h
  · simpa using boolean_component_weight
  · push_neg at h
    have hrv : r ≤ v := le_trans (Nat.le_self_pow two_ne_zero r) h.le
    have hk : 0 < v / r := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.div_eq_zero_iff]; omega
    rw [Nat.le_div_iff_mul_le hk, one_mul]
    exact Nat.div_le_self v r

theorem filtered_prime_power_positivity (r e : ℕ) (a₀ y m : ℤ) : 0 < filtered_prime_power r e a₀ y m :=
  Finset.prod_pos fun l hl =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).pos _

theorem homogeneous_poly_gcd_factorization (hM : coprime_divisibility_property) (hS : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (f_ten_is_top : eval_two_var F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : eval_two_var F x y ≠ 0) :
    coprime_part (eval_two_var F 1 0) y (eval_two_var F x y) * common_divisor_part (eval_two_var F 1 0) y (eval_two_var F x y) = y.natAbs ∧
      common_divisor_part (eval_two_var F 1 0) y (eval_two_var F x y) ∣ (eval_two_var F 1 0).natAbs ∧
      residual_part (eval_two_var F 1 0) y (eval_two_var F x y) ∣ (eval_two_var F x y).natAbs ∧
      (eval_two_var F x y).natAbs / residual_part (eval_two_var F 1 0) y (eval_two_var F x y) ∣ (eval_two_var F 1 0).natAbs ∧
      Nat.Coprime (residual_part (eval_two_var F 1 0) y (eval_two_var F x y)) (coprime_part (eval_two_var F 1 0) y (eval_two_var F x y)) :=
  hS _ _ _ f_ten_is_top hy hm fun l k hl h1 h2 => hM d F x y l k hF hxy hl h1 h2

theorem base_case_diophantine_approximation_bounds_3 (hM : coprime_divisibility_property) (hS : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (f_ten_is_top : eval_two_var F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : eval_two_var F x y ≠ 0) (hr : 1 ≤ r) : filtered_prime_power r 0 (eval_two_var F 1 0) y (eval_two_var F x y) = 1 := by
  have h_mem_filter_3 := (homogeneous_poly_gcd_factorization hM hS hF f_ten_is_top hy hxy hm).2.2.1
  unfold filtered_prime_power
  apply Finset.prod_eq_one
  intro l hl
  exfalso
  obtain ⟨l_ne_one, linear_le_tower⟩ := Finset.mem_filter.1 hl
  have ring_equiv_mul_div_identity := Nat.prime_of_mem_primeFactors l_ne_one
  have h_log_nonneg_19 : l ∣ (eval_two_var F x y).natAbs := (Nat.dvd_of_mem_primeFactors l_ne_one).trans h_mem_filter_3
  have boolean_component_weight : 1 ≤ (eval_two_var F x y).natAbs.factorization l :=
    (ring_equiv_mul_div_identity.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hm)).1 h_log_nonneg_19
  have := adjusted_exponent_at_least_one hr boolean_component_weight
  omega

theorem homogeneous_poly_eval_root (hM : coprime_divisibility_property) (hS : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2) (hT : bounded_counting_property_diophantine_approximation_bounds_3_2) (hE : pairwise_coprime_components) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (f_ten_is_top : eval_two_var F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : eval_two_var F x y ≠ 0) (hr : 2 ≤ r) (j : index_type_b_diophantine_approximation_bounds_3 (r ^ 2 + 1)) :
    eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (constraint_polynomials_diophantine_approximation_bounds_3 F (r ^ 2 + 1) j) = 0 := by
  obtain ⟨H_product_rule, -⟩ := homogeneous_poly_gcd_factorization hM hS hF f_ten_is_top hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (eval_two_var F 1 0) y (eval_two_var F x y) hr hm
  have h2 : evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inl 2) = eval_two_var F x y := rfl
  rcases j with j | e
  · fin_cases j
    · show eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (X (Sum.inl 2) - rename (embed_fin2 (r ^ 2 + 1)) F) = 0
      have hc : evaluation_point_diophantine_approximation_bounds_3 r F x y ∘ embed_fin2 (r ^ 2 + 1) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [map_sub, eval_X, eval_rename, h2, hc, sub_eq_zero]
      rfl
    · show eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      have h : y = (coprime_part (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) * (common_divisor_part (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) := by
        rw [← Nat.cast_mul, H_product_rule, Int.natAbs_of_nonneg hy.le]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero]
      exact h
  · have hd : (filtered_prime_power r e (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) ^ (e : ℕ) ∣ eval_two_var F x y := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_pow] using hdvd e
    have h0 : evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inr (e, 0)) = (filtered_prime_power r e (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) := by
      simp [evaluation_point_diophantine_approximation_bounds_3]
    have h1 : evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inr (e, 1)) =
        eval_two_var F x y / (filtered_prime_power r e (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) ^ (e : ℕ) := by
      simp [evaluation_point_diophantine_approximation_bounds_3]
    show eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, h0, h1, h2, Int.mul_ediv_cancel' hd, sub_self]

theorem valuation_bound_of_eval (hM : coprime_divisibility_property) (hS : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2) (hT : bounded_counting_property_diophantine_approximation_bounds_3_2) (hE : pairwise_coprime_components) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (f_ten_is_top : eval_two_var F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : eval_two_var F x y ≠ 0) (hr : 2 ≤ r) {B : ℝ} (hxB : negation_vector x ≤ B) (h_choose_5 : negation_vector y ≤ B)
    (h_abs_m_bound : negation_vector (eval_two_var F x y) ≤ B) (l : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1)) : negation_vector (evaluation_point_diophantine_approximation_bounds_3 r F x y l) ≤ B := by
  obtain ⟨H_product_rule, -⟩ := homogeneous_poly_gcd_factorization hM hS hF f_ten_is_top hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (eval_two_var F 1 0) y (eval_two_var F x y) hr hm
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) hxB
  rcases l with i | ⟨e, b⟩
  · fin_cases i
    · exact hxB
    · exact h_choose_5
    · exact h_abs_m_bound
    · exact (valuation_dvd_le hy.ne' (Dvd.intro _ H_product_rule)).trans h_choose_5
    · exact (valuation_dvd_le hy.ne' (Dvd.intro_left _ H_product_rule)).trans h_choose_5
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have h0 : evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inr (e, 0)) = (filtered_prime_power r e (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) := by
        simp [evaluation_point_diophantine_approximation_bounds_3]
      rw [h0]
      rcases Nat.eq_zero_or_pos (e : ℕ) with he | he
      · rw [he, base_case_diophantine_approximation_bounds_3 hM hS hF f_ten_is_top    hy.ne' hxy hm (by omega)]
        simpa [negation_vector] using hB0
      · exact (valuation_dvd_le hm ((dvd_pow_self    _ he.ne').trans (hdvd e))).trans h_abs_m_bound
    · have h1 : evaluation_point_diophantine_approximation_bounds_3 r F x y (Sum.inr (e, 1)) =
          eval_two_var F x y / (filtered_prime_power r e (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) ^ (e : ℕ) := by
        simp [evaluation_point_diophantine_approximation_bounds_3]
      rw [h1]
      exact (monotone_diophantine_approximation_bounds_3 (Int.abs_ediv_le_abs   _ _)).trans h_abs_m_bound

theorem eval_positive (hM : coprime_divisibility_property) (hS : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (f_ten_is_top : eval_two_var F 1 0 ≠ 0) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y)
    (hm : eval_two_var F x y ≠ 0) (j : ℕ) (f : index_type_diophantine_approximation_bounds_3 (r ^ 2 + 1)) :
    0 < eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (weight_polynomials (r ^ 2 + 1) j f) := by
  obtain ⟨H_product_rule, -⟩ := homogeneous_poly_gcd_factorization hM hS hF f_ten_is_top hy.ne' hxy hm
  have hu0 : 0 < coprime_part (eval_two_var F 1 0) y (eval_two_var F x y) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at H_product_rule
    exact (Int.natAbs_pos.2 hy.ne').ne H_product_rule
  rcases j with _ | j <;> rcases f with i | e
  · fin_cases i <;> simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3, hu0]
  · simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3, filtered_prime_power_positivity]
  · fin_cases i <;> simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3, hx, hy]
  · simp [weight_polynomials]

theorem pairwise_coprime_evaluations (hS : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2) (hT : bounded_counting_property_diophantine_approximation_bounds_3_2) (hE : pairwise_coprime_components) {r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hxy : IsCoprime x y) (hm : eval_two_var F x y ≠ 0) (hr : 2 ≤ r) (j : ℕ) :
    Pairwise fun f f' : index_type_diophantine_approximation_bounds_3 (r ^ 2 + 1) =>
      IsCoprime (eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (weight_polynomials (r ^ 2 + 1) j f))
        (eval (evaluation_point_diophantine_approximation_bounds_3 r F x y) (weight_polynomials (r ^ 2 + 1) j f')) := by
  obtain ⟨-, h_idempotent, h_e_eq_zero⟩ := hE hT r (eval_two_var F 1 0) y (eval_two_var F x y) hr hm
  intro f f' hff
  rcases j with _ | j <;> rcases f with i | e <;> rcases f' with i' | e'
  · fin_cases i <;> fin_cases i' <;> simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3, isCoprime_one_left, isCoprime_one_right] at hff ⊢
  · fin_cases i <;> simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3, isCoprime_one_left]
    exact (h_e_eq_zero e').symm
  · fin_cases i' <;> simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3, isCoprime_one_right]
    exact h_e_eq_zero e
  · simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3]
    exact h_idempotent _ _ fun h => hff (congrArg Sum.inr (Fin.ext h))
  · fin_cases i <;> fin_cases i' <;> simp [weight_polynomials, evaluation_point_diophantine_approximation_bounds_3] at hff ⊢
    · exact hxy
    · exact hxy.symm
  · simp [weight_polynomials, isCoprime_one_right]
  · simp [weight_polynomials, isCoprime_one_left]
  · simp [weight_polynomials, isCoprime_one_left]

end bounded_height_framework.diophantine_approximation_bounds_2
