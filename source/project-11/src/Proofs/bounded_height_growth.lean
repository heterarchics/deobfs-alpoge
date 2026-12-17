import Proofs.integral_closure_height

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_closure.height_bound_arithmetic
open multivariate_polynomial_homogeneous.number_field_height_closure MvPolynomial

section House

variable {X s : ℕ}

private theorem two_le_X_mul_r_height_bound_arithmetic_2 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem zero_bounded_growth_and_height_estimates (hX : 2 ≤ X) (b : ℕ) : bounded_growth_embeddings X b (0 : integral_closure_of_multivariate_polys s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [two_le_X_mul_r_height_bound_arithmetic_2 hX hr]) b

theorem one_bounded_growth_and_height_estimates (hX : 2 ≤ X) (b : ℕ) : bounded_growth_embeddings X b (1 : integral_closure_of_multivariate_polys s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [two_le_X_mul_r_height_bound_arithmetic_2 hX hr])

theorem nat_cast_has_bounded_height (hX : 2 ≤ X) (n : ℕ) : bounded_growth_embeddings X n (n : integral_closure_of_multivariate_polys s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (two_le_X_mul_r_height_bound_arithmetic_2 hX hr) n

theorem int_cast_has_bounded_height {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : bounded_growth_embeddings X b (c : integral_closure_of_multivariate_polys s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have hc' : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have h_constant_bound : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using h_constant_bound
  exact hc'.trans <|
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b

variable (hH : integral_element_height_closure_props) (hX : 2 ≤ X)
include hH hX

theorem monotone_exponent_bounded_growth_and_height_estimates {a b : ℕ} {y : integral_closure_of_multivariate_polys s} (h : bounded_growth_embeddings X a y) (hab : a ≤ b) : bounded_growth_embeddings X b y :=
  (hH s X a b y y hX).1 h hab

theorem neg_bounded_growth_and_height_estimates {b : ℕ} {y : integral_closure_of_multivariate_polys s} (h : bounded_growth_embeddings X b y) : bounded_growth_embeddings X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem height_add_le_max_succ {a b : ℕ} {y y' : integral_closure_of_multivariate_polys s} (h : bounded_growth_embeddings X a y) (h' : bounded_growth_embeddings X b y') :
    bounded_growth_embeddings X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem height_mul_le_add_bounded_growth_and_height_estimates {a b : ℕ} {y y' : integral_closure_of_multivariate_polys s} (h : bounded_growth_embeddings X a y) (h' : bounded_growth_embeddings X b y') :
    bounded_growth_embeddings X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem height_val_of_height_bound {b : ℕ} {P : mv_polynomial_int s} (h : size_constraints X b P) : bounded_growth_embeddings X b (poly_to_integral_closure_map P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem height_pow_le_mul_bounded_growth_and_height_estimates {b : ℕ} {y : integral_closure_of_multivariate_polys s} (h : bounded_growth_embeddings X b y) (k : ℕ) : bounded_growth_embeddings X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using one_bounded_growth_and_height_estimates (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact height_mul_le_add_bounded_growth_and_height_estimates hH hX ih h

theorem sum_has_bounded_height {ι : Type*} (t : Finset ι) (g : ι → integral_closure_of_multivariate_polys s) {a : ℕ}
    (h : ∀ i ∈ t, bounded_growth_embeddings X a (g i)) : bounded_growth_embeddings X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_bounded_growth_and_height_estimates (s := s) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    refine monotone_exponent_bounded_growth_and_height_estimates hH hX (height_add_le_max_succ hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    rw [Nat.succ_mul]
    omega

end House

section Fraction

variable {X s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s}

theorem height_bound_of_element_in_K (hX : 2 ≤ X) {b : ℕ} (y : integral_closure_of_multivariate_polys s) (hy : (y : algebraic_closure_rational_function s) ∈ K)
    (h : bounded_growth_embeddings X b y) :
    bounded_height_ratio X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, one_bounded_growth_and_height_estimates hX b, one_ne_zero, by simp⟩

theorem height_bound_zero (hX : 2 ≤ X) (b : ℕ) : bounded_height_ratio X b (0 : K) :=
  ⟨0, 1, by simp, by simp, zero_bounded_growth_and_height_estimates hX b, one_bounded_growth_and_height_estimates hX b, one_ne_zero, by simp⟩

theorem height_bound_one_height_bound_arithmetic_2 (hX : 2 ≤ X) (b : ℕ) : bounded_height_ratio X b (1 : K) :=
  ⟨1, 1, by simp, by simp, one_bounded_growth_and_height_estimates hX b, one_bounded_growth_and_height_estimates hX b, one_ne_zero, by simp⟩

theorem height_bound_integer (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : bounded_height_ratio X b (c : K) :=
  ⟨c, 1, by simp, by simp, int_cast_has_bounded_height c hc, one_bounded_growth_and_height_estimates hX b, one_ne_zero, by simp⟩

variable (hH : integral_element_height_closure_props) (hX : 2 ≤ X)
include hH hX

theorem height_bound_monotone_height_bound_arithmetic_2 {a b : ℕ} {f : K} (h : bounded_height_ratio X a f) (hab : a ≤ b) : bounded_height_ratio X b f :=
  let ⟨y, z, hy, hz, h_witness_8, h_mem_6, norm_nonneg_z, he⟩ := h
  ⟨y, z, hy, hz, monotone_exponent_bounded_growth_and_height_estimates hH hX h_witness_8 hab, monotone_exponent_bounded_growth_and_height_estimates hH hX h_mem_6 hab, norm_nonneg_z, he⟩

theorem isHeighty_neg {b : ℕ} {f : K} (h : bounded_height_ratio X b f) : bounded_height_ratio X b (-f) := by
  obtain ⟨y, z, hy, hz, h_witness_8, h_mem_6, norm_nonneg_z, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, neg_bounded_growth_and_height_estimates hH hX h_witness_8, h_mem_6, norm_nonneg_z, ?_⟩
  push_cast
  linear_combination -he

theorem height_bound_mul_height_bound_arithmetic_2 {a c : ℕ} {f g : K} (h : bounded_height_ratio X a f) (h' : bounded_height_ratio X c g) :
    bounded_height_ratio X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, h_witness_8, h_mem_6, norm_nonneg_z, he⟩ := h
  obtain ⟨y', z', hy', hz', h_witness_4, h_satisfiability_le, h_z_ne_zero, coroot_commutes_with_other_e⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    height_mul_le_add_bounded_growth_and_height_estimates hH hX h_witness_8 h_witness_4, height_mul_le_add_bounded_growth_and_height_estimates hH hX h_mem_6 h_satisfiability_le, mul_ne_zero norm_nonneg_z h_z_ne_zero, ?_⟩
  push_cast
  linear_combination ((g : algebraic_closure_rational_function s) * z') * he + (y : algebraic_closure_rational_function s) * coroot_commutes_with_other_e

theorem height_bound_add_height_bound_arithmetic_2 {a c : ℕ} {f g : K} (h : bounded_height_ratio X a f) (h' : bounded_height_ratio X c g) :
    bounded_height_ratio X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, h_witness_8, h_mem_6, norm_nonneg_z, he⟩ := h
  obtain ⟨y', z', hy', hz', h_witness_4, h_satisfiability_le, h_z_ne_zero, coroot_commutes_with_other_e⟩ := h'
  have hnum := height_add_le_max_succ hH hX (height_mul_le_add_bounded_growth_and_height_estimates hH hX h_witness_8 h_satisfiability_le) (height_mul_le_add_bounded_growth_and_height_estimates hH hX h_mem_6 h_witness_4)
  rw [max_self] at hnum
  refine ⟨y * z' + z * y', z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hz hy'),
    by simpa using K.mul_mem hz hz', hnum, monotone_exponent_bounded_growth_and_height_estimates hH hX (height_mul_le_add_bounded_growth_and_height_estimates hH hX h_mem_6 h_satisfiability_le) (by omega),
    mul_ne_zero norm_nonneg_z h_z_ne_zero, ?_⟩
  push_cast
  linear_combination (z' : algebraic_closure_rational_function s) * he + (z : algebraic_closure_rational_function s) * coroot_commutes_with_other_e

omit hH in
theorem height_bound_inv {b : ℕ} {f : K} (h : bounded_height_ratio X b f) : bounded_height_ratio X b f⁻¹ := by
  obtain rfl | hf := eq_or_ne f 0
  · simpa using height_bound_zero hX b
  obtain ⟨y, z, hy, hz, h_witness_8, h_mem_6, norm_nonneg_z, he⟩ := h
  have hf' : (f : algebraic_closure_rational_function s) ≠ 0 := by simpa using hf
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [hf, norm_nonneg_z] at he
  refine ⟨z, y, hz, hy, h_mem_6, h_witness_8, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, inv_mul_cancel_left₀ hf']

theorem height_bound_sum_height_bound_arithmetic_2 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, bounded_height_ratio X a (g i)) :
    bounded_height_ratio X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using height_bound_zero (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact height_bound_monotone_height_bound_arithmetic_2 hH hX (height_bound_add_height_bound_arithmetic_2 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (le_of_eq (by ring))

theorem height_bound_prod {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, bounded_height_ratio X a (g i)) :
    bounded_height_ratio X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using height_bound_one_height_bound_arithmetic_2 (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact height_bound_mul_height_bound_arithmetic_2 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem integral_power_bounded_growth_and_height_estimates {a : ℕ} {f : K} (h : bounded_height_ratio X a f) (k : ℕ) : bounded_height_ratio X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using height_bound_one_height_bound_arithmetic_2 (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact height_bound_mul_height_bound_arithmetic_2 hH hX ih h

theorem integral_unit_smul {a : ℕ} {f : K} (h : bounded_height_ratio X a f) (u : ℤˣ) : bounded_height_ratio X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using isHeighty_neg hH hX h

end Fraction

end multivariate_polynomial_homogeneous.number_field_height_closure.height_bound_arithmetic
