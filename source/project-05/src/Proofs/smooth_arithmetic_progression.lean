module
public import Proofs.resultant_height_bounds_3
public import Proofs.vojta_height_conjectures

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial diophantine_approximation_height_bounds

def bounded_arithmetic_progression_property (B : ℕ) : Prop :=
  ∀ a r : ℤ, r ≠ 0 → IsCoprime a r → (∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ squarefree_2 (a + k * r)) →
    |a| ≤ (B : ℤ) ∧ |r| ≤ (B : ℤ)

def explicit_bound_from_K (K : ℕ → ℕ → ℕ → ℕ) : ℕ := (5 ^ 5 * K 5 50 3 ^ 2) ^ 2

private lemma smooth_mul_closed {x y : ℤ} (hx : squarefree_2 x) (hy : squarefree_2 y) : squarefree_2 (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma radix_one_le (m : ℕ) : 1 ≤ radical_diophantine_approximation_height_bounds m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma radix_le_self {m : ℕ} (hm : m ≠ 0) : radical_diophantine_approximation_height_bounds m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma submultiplicative_valuation_height_bounds_5_2 (m n : ℕ) : radical_diophantine_approximation_height_bounds (m * n) ≤ radical_diophantine_approximation_height_bounds m * radical_diophantine_approximation_height_bounds n := by
  have hm1 := radix_one_le m
  have hn1 := radix_one_le n
  have h0 : radical_diophantine_approximation_height_bounds 0 = 1 := by simp [radical_diophantine_approximation_height_bounds]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h0, one_mul]
    exact hn1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h0, mul_one]
    exact hm1
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma radical_squared_bound {x : ℤ} (hx0 : x ≠ 0) (hx : squarefree_2 x) : radical_diophantine_approximation_height_bounds x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold radical_diophantine_approximation_height_bounds
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private lemma evaluate_homogeneous_form (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (homogenized_polynomial_value f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum, homogenized_polynomial_value]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

private def shifted_linear_polynomial : ℤ[X] := ∏ i ∈ Finset.range 5, (X + C (i : ℤ))

private lemma shifted_linear_polynomial_degree : shifted_linear_polynomial.natDegree = 5 := by
  rw [shifted_linear_polynomial, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => natDegree_X_add_C (i : ℤ)]
  simp

private lemma prod_five_consecutive_ints_separable : (shifted_linear_polynomial.map (Int.castRingHom ℚ)).Separable := by
  have h : shifted_linear_polynomial.map (Int.castRingHom ℚ) = ∏ i ∈ Finset.range 5, (X - C (-(i : ℚ))) := by
    simp [shifted_linear_polynomial, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  exact_mod_cast neg_inj.mp hij

private lemma prod_five_consecutive_ints_eval (x : ℚ) :
    (shifted_linear_polynomial.map (Int.castRingHom ℚ)).eval x = x * (x + 1) * (x + 2) * (x + 3) * (x + 4) := by
  simp [shifted_linear_polynomial, Finset.prod_range_succ]

private lemma prod_five_arith_progression (a : ℤ) {r : ℤ} (hr : r ≠ 0) :
    homogenized_polynomial_value shifted_linear_polynomial a r = a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have h := evaluate_homogeneous_form shifted_linear_polynomial a hr
  rw [shifted_linear_polynomial_degree, prod_five_consecutive_ints_eval] at h
  have h' : (homogenized_polynomial_value shifted_linear_polynomial a r : ℚ) =
      ((a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) : ℤ) : ℚ) := by
    rw [h]
    push_cast
    field_simp
  exact_mod_cast h'

private lemma prod_five_consecutive_ints_expanded : shifted_linear_polynomial =
    X ^ 5 + C 10 * X ^ 4 + C 35 * X ^ 3 + C 50 * X ^ 2 + C 24 * X ^ 1 := by
  simp only [shifted_linear_polynomial, Finset.prod_range_succ, Finset.prod_range_zero, map_ofNat, map_natCast]
  push_cast
  ring

private lemma prod_five_consecutive_ints_coeff_bound (i : ℕ) : |shifted_linear_polynomial.coeff i| ≤ (50 : ℕ) := by
  rw [prod_five_consecutive_ints_expanded]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | norm_num

private lemma prod_five_consecutive_ints_height_bound {K : ℝ}
    (k_div_r_nonneg : ∀ a b : ℤ, IsCoprime a b → b * homogenized_polynomial_value shifted_linear_polynomial a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((shifted_linear_polynomial.natDegree : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1)) ≤
        K * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value shifted_linear_polynomial a b).natAbs : ℝ))
    {a r : ℤ} (hr : r ≠ 0) (co_intertwining : IsCoprime a r)
    (hk : ∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ squarefree_2 (a + k * r)) :
    max |(a : ℝ)| |(r : ℝ)| ≤ (5 ^ 5 * K ^ 2) ^ 2 := by
  obtain ⟨h0, p0⟩ : a ≠ 0 ∧ squarefree_2 a := by simpa using hk 0 (by norm_num)
  obtain ⟨h1, p1⟩ : a + r ≠ 0 ∧ squarefree_2 (a + r) := by simpa using hk 1 (by norm_num)
  obtain ⟨h2, p2⟩ : a + 2 * r ≠ 0 ∧ squarefree_2 (a + 2 * r) := by simpa using hk 2 (by norm_num)
  obtain ⟨h3, two_pow_le_ack_three⟩ : a + 3 * r ≠ 0 ∧ squarefree_2 (a + 3 * r) := by simpa using hk 3 (by norm_num)
  obtain ⟨h4, pow_four_le_two_pow⟩ : a + 4 * r ≠ 0 ∧ squarefree_2 (a + 4 * r) := by simpa using hk 4 (by norm_num)
  set M : ℤ := a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) with hM
  have omega1_relation : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4
  have hMp : squarefree_2 M :=
    smooth_mul_closed (smooth_mul_closed (smooth_mul_closed (smooth_mul_closed p0 p1) p2) two_pow_le_ack_three) pow_four_le_two_pow
  have kernel_nonzero : r * homogenized_polynomial_value shifted_linear_polynomial a r ≠ 0 := by
    rw [prod_five_arith_progression a hr]
    exact mul_ne_zero hr omega1_relation
  have ideal_restriction_norm_bound := k_div_r_nonneg a r co_intertwining kernel_nonzero
  rw [prod_five_arith_progression a hr, shifted_linear_polynomial_degree] at ideal_restriction_norm_bound
  have h_height_bound_sq : radical_diophantine_approximation_height_bounds (r * M).natAbs ^ 2 ≤ r.natAbs ^ 2 * M.natAbs := by
    rw [Int.natAbs_mul]
    calc radical_diophantine_approximation_height_bounds (r.natAbs * M.natAbs) ^ 2 ≤ (r.natAbs * radical_diophantine_approximation_height_bounds M.natAbs) ^ 2 :=
          Nat.pow_le_pow_left ((submultiplicative_valuation_height_bounds_5_2 _ _).trans
            (Nat.mul_le_mul_right _ (radix_le_self (Int.natAbs_ne_zero.mpr hr)))) 2
      _ = r.natAbs ^ 2 * radical_diophantine_approximation_height_bounds M.natAbs ^ 2 := mul_pow _ _ _
      _ ≤ r.natAbs ^ 2 * M.natAbs := Nat.mul_le_mul_left _ (radical_squared_bound omega1_relation hMp)
  set H : ℝ := max |(a : ℝ)| |(r : ℝ)| with hH
  set R : ℝ := (radical_diophantine_approximation_height_bounds (r * M).natAbs : ℝ) with r_def
  have h_analytic_ball : |(r : ℝ)| ≤ H := le_max_right _ _
  have hom_component_ne_zero : |(a : ℝ)| ≤ H := le_max_left _ _
  have one_le_h : 1 ≤ H := by
    have : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    linarith
  have h_alg_indep_apply : 0 < H := by linarith
  have log_height_bound : ∀ k : ℝ, 0 ≤ k → k ≤ 4 → |(a : ℝ) + k * r| ≤ 5 * H := by
    intro k transition_matrix_existence tk_plus_one_le
    calc |(a : ℝ) + k * r| ≤ |(a : ℝ)| + |k * (r : ℝ)| := abs_add_le _ _
      _ = |(a : ℝ)| + k * |(r : ℝ)| := by rw [abs_mul, abs_of_nonneg transition_matrix_existence]
      _ ≤ H + 4 * H := by nlinarith [abs_nonneg (r : ℝ)]
      _ = 5 * H := by ring
  have h_impl_prop : |(M : ℝ)| ≤ (5 * H) ^ 5 := by
    have e : |(M : ℝ)| = |(a : ℝ) + 0 * r| * |(a : ℝ) + 1 * r| * |(a : ℝ) + 2 * r| *
        |(a : ℝ) + 3 * r| * |(a : ℝ) + 4 * r| := by
      simp only [hM]; push_cast; simp [abs_mul]
    rw [e, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr <;> exact log_height_bound _ (by norm_num) (by norm_num)
  have valuation_compat : R ^ 2 ≤ 5 ^ 5 * H ^ 7 := by
    have hc : (R ^ 2 : ℝ) ≤ (r.natAbs : ℝ) ^ 2 * (M.natAbs : ℝ) := by
      simp only [r_def]; exact_mod_cast h_height_bound_sq
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hc
    calc R ^ 2 ≤ |(r : ℝ)| ^ 2 * |(M : ℝ)| := hc
      _ ≤ H ^ 2 * (5 * H) ^ 5 := by gcongr
      _ = 5 ^ 5 * H ^ 7 := by ring
  have exp_nilpotent_intertiner : ((5 : ℕ) : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1) = 15 / 4 := by norm_num
  rw [exp_nilpotent_intertiner] at ideal_restriction_norm_bound
  have hsq : (H ^ (15 / 4 : ℝ)) ^ 2 = H ^ 7 * Real.sqrt H := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_alg_indep_apply.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast H 7,
      ← Real.rpow_add h_alg_indep_apply]
    norm_num
  have r_nonneg : 0 ≤ R := Nat.cast_nonneg _
  have coeff_neg_eq_zero : H ^ 7 * Real.sqrt H ≤ H ^ 7 * (5 ^ 5 * K ^ 2) := by
    have hE : 0 ≤ H ^ (15 / 4 : ℝ) := by positivity
    calc H ^ 7 * Real.sqrt H = (H ^ (15 / 4 : ℝ)) ^ 2 := hsq.symm
      _ ≤ (K * R) ^ 2 := pow_le_pow_left₀ hE ideal_restriction_norm_bound 2
      _ = K ^ 2 * R ^ 2 := mul_pow _ _ _
      _ ≤ K ^ 2 * (5 ^ 5 * H ^ 7) := mul_le_mul_of_nonneg_left valuation_compat (sq_nonneg K)
      _ = H ^ 7 * (5 ^ 5 * K ^ 2) := by ring
  have hs : Real.sqrt H ≤ 5 ^ 5 * K ^ 2 := le_of_mul_le_mul_left coeff_neg_eq_zero (by positivity)
  calc H = Real.sqrt H ^ 2 := (Real.sq_sqrt h_alg_indep_apply.le).symm
    _ ≤ (5 ^ 5 * K ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

theorem main_construction_from_K {K : ℕ → ℕ → ℕ → ℕ} (h : resultant_height_bound_general K) :
    bounded_arithmetic_progression_property (explicit_bound_from_K K) := by
  intro a r hr co_intertwining hk
  have hB := prod_five_consecutive_ints_height_bound (K := (K shifted_linear_polynomial.natDegree 50 3 : ℝ))
    (fun a b hab kernel_nonzero => h shifted_linear_polynomial prod_five_consecutive_ints_separable 50 3 prod_five_consecutive_ints_coeff_bound a b hab kernel_nonzero)
    hr co_intertwining hk
  rw [shifted_linear_polynomial_degree] at hB
  have hC : ((explicit_bound_from_K K : ℤ) : ℝ) = (5 ^ 5 * (K 5 50 3 : ℝ) ^ 2) ^ 2 := by
    simp [explicit_bound_from_K]
    norm_num
  have ha : (|a| : ℝ) ≤ ((explicit_bound_from_K K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_left _ _).trans hB
  have hr' : (|r| : ℝ) ≤ ((explicit_bound_from_K K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_right _ _).trans hB
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hr'⟩

theorem main_result_valuation_height_bounds_5_4 {B : ℕ} (h : bounded_arithmetic_progression_property B) : five_term_squarefree_finite := by
  refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ)) B)).subset ?_
  rintro ⟨a, r⟩ ⟨hr, co_intertwining, hk⟩
  obtain ⟨ha, hr'⟩ := h a r hr co_intertwining hk
  exact ⟨abs_le.mp ha, abs_le.mp hr'⟩

end valuation_height_bounds_4
