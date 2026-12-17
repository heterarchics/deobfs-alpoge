import Proofs.hasse_derivative_lift
import Proofs.total_degree_bounds
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open bounded_height_framework
namespace height_bounds
open Polynomial bounded_height_framework.V.algebraic_independence_bounding

variable {σ : Type}

def divisibility_condition_def_height_bound_divisibility (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧
      bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent s F

theorem power_le_exp_bound_height_bounds_2 (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y

theorem constant_polynomial_size_bound {D y g : ℕ} (h : D * y ≤ g) :
    bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (power_le_exp_bound_height_bounds_2 D y).trans (Nat.pow_le_pow_right (by norm_num) h))

theorem divisibility_condition_def_height_bound_divisibility.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : divisibility_condition_def_height_bound_divisibility D x s q)
    (hs : s ≤ s') :
    divisibility_condition_def_height_bound_divisibility D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 hs hb⟩

theorem zero_polynomial_satisfies_condition (D x s : ℕ) : divisibility_condition_def_height_bound_divisibility D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x s⟩

theorem divisibility_condition_def_height_bound_divisibility.predicate_increment_exponent {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : divisibility_condition_def_height_bound_divisibility D x s q) (y : ℕ) :
    divisibility_condition_def_height_bound_divisibility D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height
      (constant_polynomial_size_bound le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]

theorem matrix_product_height_bound_height_bound_divisibility {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (A i j)) (hB : ∀ i j, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent h (B i j))
    (i j : Fin n) :
    bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds Finset.univ _
      fun l _ => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (hA i l) (hB l j)

theorem matrix_power_height_bound_height_bound_divisibility {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (A i j)) (m : ℕ) (i j : Fin n) :
    bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (by simp)
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _
  | succ m ih =>
    rw [pow_succ]
    exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (le_of_eq
        (by ring)) (matrix_product_height_bound_height_bound_divisibility (fun i j => ih i j) hA i j)

theorem rename_some_eq_const (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

theorem charpoly_coeff_height_bound_height_bound_divisibility {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent s (A i j)) (k : ℕ) :
    bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
        (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _))
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
            (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.neg_preserves_height_bound
                (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves (hA i j) _)))
    · rw [zero_add]; exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by omega)
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.neg_preserves_height_bound
              (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves (hA i j) _))
  have det_bound_divisibility := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.gheight_matrix_det B hB
  have is_unit_preserved_under_ring_map : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, rename_some_eq_const,
          MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, rename_some_eq_const]
  have h := (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.option_equiv_preserves_property_polynomial_norm_height_bounds det_bound_divisibility).2 k
  rw [is_unit_preserved_under_ring_map] at h
  simpa using h

theorem comp_const_mul_X_coeff_height_bounds_2 {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]

theorem charpoly_smul_comp_height_bound_divisibility {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R)
    (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]

theorem charpoly_coeff_height_with_integer_lift {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (block_count_matrix : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h_det_eq : block_count_matrix.map (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent s (block_count_matrix i j)) (k : ℕ) :
    divisibility_condition_def_height_bound_divisibility D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((total_degree_bounds.charpoly_natDegree_le_n A).trans_lt hk)]
    exact zero_polynomial_satisfies_condition _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * block_count_matrix.charpoly.coeff k, ?_,
    height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (constant_polynomial_size_bound
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (charpoly_coeff_height_bound_height_bound_divisibility block_count_matrix hs k)⟩
  have h1 := congrArg (fun p => p.coeff k)
      (charpoly_smul_comp_height_bound_divisibility (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [comp_const_mul_X_coeff_height_bounds_2, coeff_C_mul, Fintype.card_fin] at h1
  rw [← h_det_eq, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1

theorem resultant_coeff_height_bound {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, divisibility_condition_def_height_bound_divisibility D x s (g.coeff i)) (i : ℕ) :
    divisibility_condition_def_height_bound_divisibility D (x + 1) (D + s) ((normalized_derivative_hensel_lift_main_2 n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [normalized_derivative_hensel_lift_main_2, coeff_smul, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using zero_polynomial_satisfies_condition (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height ?_) hb⟩
  · rw [map_mul, hF, MvPolynomial.map_C, normalized_derivative_hensel_lift_main_2, coeff_smul, coeff_derivative,
      MvPolynomial.smul_eq_C_mul]
    have h1 : ((i : MvPolynomial σ ℚ) + 1) = MvPolynomial.C ((i : ℚ) + 1) := by simp
    rw [h1]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have key : (Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ) * (((n + 1) * e : ℕ) : ℚ) ^ x =
        (((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1)) := by
      simp only [eq_intCast]
      push_cast
      field_simp
      ring
    calc MvPolynomial.C ((Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ)) *
          (MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ x) * g.coeff (i + 1))
        = MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1))) *
            g.coeff (i + 1) := by rw [← key, map_mul, mul_assoc]
      _ = _ := by simp only [map_mul]; ring
  · rw [Int.natAbs_natCast]
    calc e * (i + 1) ≤ (n + 1) * e := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      _ ≤ 2 ^ ((n + 1) * e) := Nat.lt_two_pow_self.le

theorem arithmetic_identity_n_m {n m x : ℕ} (hm : m ≤ n + 1) :
    x + (n + 1) * (x + 1) = (n + 1 - m) * (x + 1) + x + (x + 1) * m := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  rw [hr, show m + r - m = r by omega]
  ring

theorem subresultant_coeff_height_bound {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, divisibility_condition_def_height_bound_divisibility D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    divisibility_condition_def_height_bound_divisibility D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((hasse_charpoly n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := resultant_coeff_height_bound hD hg hc
  choose H hH h_second_component_3 using hh
  choose G hG approx_comap_prop using hc
  let index_type_2 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have h_shifted_threshold : index_type_2.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      companion_matrix_hensel_lift_main_2_3 n (normalized_derivative_hensel_lift_main_2 n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [index_type_2, companion_matrix_hensel_lift_main_2_3, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have range_bdd_above : ∀ i j, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (D + s) (index_type_2 i j) := by
    intro i j
    simp only [index_type_2, Matrix.of_apply]
    split_ifs
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.neg_preserves_height_bound (h_second_component_3 i)
    · exact constant_polynomial_size_bound (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _
  have house_pow_le_pow_house : ∀ m, (index_type_2 ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      companion_matrix_hensel_lift_main_2_3 n (normalized_derivative_hensel_lift_main_2 n g) ^ m := fun m => by
    rw [Matrix.map_pow, h_shifted_threshold, _root_.smul_pow]
  let block_count_matrix : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G
        (m + k)) • index_type_2 ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have h_det_eq : block_count_matrix.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (companion_matrix_hensel_lift_main_2_3 n (normalized_derivative_hensel_lift_main_2 n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [block_count_matrix]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply,
      Matrix.sum_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have pm_intertwining := congrFun (congrFun (house_pow_le_pow_house m) i) j
    rw [Matrix.map_apply] at pm_intertwining
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, pm_intertwining, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, arithmetic_identity_n_m hm', pow_add, pow_add,
      pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have prod_in_weight_submodule : ∀ i j, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (block_count_matrix i j) := by
    intro i j
    simp only [block_count_matrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds (Finset.range (n + 2)) _
        fun m hm => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height
        (constant_polynomial_size_bound (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (g := 2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_))
            (approx_comap_prop (m + k)))
            (matrix_power_height_bound_height_bound_divisibility range_bdd_above m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := charpoly_coeff_height_with_integer_lift _ block_count_matrix h_det_eq prod_in_weight_submodule i
  simpa [hasse_charpoly] using this

theorem subresultant_coeff_height_bound_simplified {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, divisibility_condition_def_height_bound_divisibility D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    divisibility_condition_def_height_bound_divisibility D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D))
        ((hasse_charpoly n k g).coeff i) := by
  refine (subresultant_coeff_height_bound hD hk hg hc hxs i).mono ?_
  have h_n_le_d : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
  have key : D * (x + (n + 1) * (x + 1)) +
      ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n) ≤
      12 * (n + 1) * (s + D) := by nlinarith
  calc _ = n * (D * (x + (n + 1) * (x + 1)) +
        ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 +
            n)) := by ring
    _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
    _ = _ := by ring

theorem subresultant_chain_height_bound {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, divisibility_condition_def_height_bound_divisibility D x s (g.coeff i)) →
    ∀ q ∈ hasse_derivative_list n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      divisibility_condition_def_height_bound_divisibility D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
  | 0, _, _, _, _, _, _, _, q, hq => by simp [hasse_derivative_list] at hq
  | n + 1, x, s, g, hfac, hg, hxs, hc, q, hq => by
    simp only [hasse_derivative_list, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hq
    have hdvd : (n + 1) ∣ D := (Nat.dvd_factorial (by omega) le_rfl).trans hfac
    have h_adjoin_divisibility : n.factorial ∣ D := (Nat.factorial_dvd_factorial (by omega)).trans hfac
    have hF : 0 < n.factorial := Nat.factorial_pos n
    have hP : 0 < 13 ^ n := by positivity
    rw [Nat.factorial_succ, pow_succ 13 n]
    rcases hq with (⟨i, -, rfl⟩ | hq) | ⟨k, hk, hq⟩
    · refine ⟨x, ?_, (hc i).mono ?_⟩
      · have : 1 ≤ ((n + 1) * n.factorial) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        nlinarith
      · have : 1 ≤ 13 ^ n * 13 * ((n + 1) * n.factorial) ^ 2 :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc s ≤ 1 * (s + D) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ this
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hasse_derivative_list] at hq
      obtain ⟨x', hx', h'⟩ := subresultant_chain_height_bound hD0 n (x + 1) (D + s) (normalized_derivative_hensel_lift_main_2 n g) h_adjoin_divisibility
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (resultant_coeff_height_bound hdvd hg hc) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h5 : 2 ≤ (n + 1) ^ 2 := by nlinarith
        have h4 : x + 1 + 1 ≤ (n + 1) ^ 2 * (x + 1) := by
          nlinarith [Nat.mul_le_mul_right (x + 1) h5]
        calc x' + 1 ≤ n.factorial ^ 2 * (x + 1 + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (D + s + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by
              have h5 : 2 ≤ 13 * (n + 1) ^ 2 := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s + D) h5])
          _ = _ := by ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
      have h_n_le_d : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := subresultant_chain_height_bound hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (hasse_charpoly n k g) h_adjoin_divisibility
            (total_degree_bounds.charpoly_natDegree_le_n _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (subresultant_coeff_height_bound_simplified hD0 hdvd hk' hg hc hxs) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h4 : n * (x + (n + 1) * (x + 1)) + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith
        calc x' + 1 ≤ n.factorial ^ 2 * (n * (x + (n + 1) * (x + 1)) + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (12 * n * (n + 1) * (s + D) + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring

end height_bounds
end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
