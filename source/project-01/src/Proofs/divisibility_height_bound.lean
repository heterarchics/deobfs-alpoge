module
public import Proofs.hasse_derivative_companion
public import Proofs.mv_polynomial_l1_norm
public import Proofs.coeff_total_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.One
namespace height_bounds
open Polynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.polynomial_l1_norm_height

variable {σ : Type}

def divisibility_with_height_def (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧ bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions s F

theorem pow_le_exp (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y

theorem power_constant {D y g : ℕ} (h : D * y ≤ g) :
    bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  height_C_polynomial_l1_norm_height (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (pow_le_exp D y).trans (Nat.pow_le_pow_right (by norm_num) h))

theorem divisibility_with_height_def.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : divisibility_with_height_def D x s q) (hs : s ≤ s') :
    divisibility_with_height_def D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, poly_degree_monotone_algebraic_independence_bounding hs hb⟩

theorem height_zero_poly (D x s : ℕ) : divisibility_with_height_def D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, coeff_bound_zero_coefficient_bound_shift s⟩

theorem divisibility_with_height_def.height_shift_x {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : divisibility_with_height_def D x s q) (y : ℕ) :
    divisibility_with_height_def D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, coeff_bound_mul_coefficient_bound_shift (power_constant le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]

theorem height_matrix_product {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions g (A i j)) (hB : ∀ i j, bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions h (B i j)) (i j : Fin n) :
    bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using order_bound_sum Finset.univ _ fun l _ => coeff_bound_mul_coefficient_bound_shift (hA i l) (hB l j)

theorem height_matrix_power {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions g (A i j)) (m : ℕ) (i j : Fin n) :
    bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact height_C_polynomial_l1_norm_height (by simp)
    · exact coeff_bound_zero_coefficient_bound_shift _
  | succ m ih =>
    rw [pow_succ]
    exact poly_degree_monotone_algebraic_independence_bounding (le_of_eq (by ring)) (height_matrix_product (fun i j => ih i j) hA i j)

theorem rename_some_eq_const (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

theorem height_charpoly_coeff {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions s (A i j)) (k : ℕ) :
    bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact degree_add_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding (by omega) (coeff_bound_variable_coefficient_bound_shift _))
        (poly_degree_monotone_algebraic_independence_bounding (by omega) (degree_neg_height_degree_bounds_2 (height_rename_height_degree_bounds_2 (hA i j) _)))
    · rw [zero_add]; exact poly_degree_monotone_algebraic_independence_bounding (by omega) (degree_neg_height_degree_bounds_2 (height_rename_height_degree_bounds_2 (hA i j) _))
  have det_bound_divisibility := height_matrix_det_bound B hB
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, rename_some_eq_const, MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, rename_some_eq_const]
  have h := (implies_optionEquivLeft det_bound_divisibility).2 k
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at h
  simpa using h

theorem comp_const_mul_coeff {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]

theorem charpoly_smul_comp_height_bounds_2 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R) (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]

theorem height_charpoly_coeff_rational {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (block_count_matrix : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h_det_eq : block_count_matrix.map (MvPolynomial.map (Int.castRingHom ℚ)) = (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions s (block_count_matrix i j)) (k : ℕ) :
    divisibility_with_height_def D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((total_degree_bounds.charpoly_natDegree_le_n A).trans_lt hk)]
    exact height_zero_poly _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * block_count_matrix.charpoly.coeff k, ?_,
    coeff_bound_mul_coefficient_bound_shift (power_constant (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (height_charpoly_coeff block_count_matrix hs k)⟩
  have h1 := congrArg (fun p => p.coeff k) (charpoly_smul_comp_height_bounds_2 (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [comp_const_mul_coeff, coeff_C_mul, Fintype.card_fin] at h1
  rw [← h_det_eq, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1

theorem height_resultant_coeff {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, divisibility_with_height_def D x s (g.coeff i)) (i : ℕ) :
    divisibility_with_height_def D (x + 1) (D + s) ((normalized_derivative_hensel_lift_main_2 n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [normalized_derivative_hensel_lift_main_2, coeff_smul, coeff_derivative, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using height_zero_poly (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_, coeff_bound_mul_coefficient_bound_shift (height_C_polynomial_l1_norm_height ?_) hb⟩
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

theorem height_subresultant_coeff {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, divisibility_with_height_def D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    divisibility_with_height_def D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((hasse_charpoly n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := height_resultant_coeff hD hg hc
  choose H hH h_second_component_25 using hh
  choose G hG approx_comap_prop using hc
  let is_annihilated_by_ad : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have h_shifted_threshold : is_annihilated_by_ad.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      companion_matrix_hensel_lift_main_2_3 n (normalized_derivative_hensel_lift_main_2 n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [is_annihilated_by_ad, companion_matrix_hensel_lift_main_2_3, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have range_bdd_above : ∀ i j, bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions (D + s) (is_annihilated_by_ad i j) := by
    intro i j
    simp only [is_annihilated_by_ad, Matrix.of_apply]
    split_ifs
    · exact degree_neg_height_degree_bounds_2 (h_second_component_25 i)
    · exact power_constant (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact coeff_bound_zero_coefficient_bound_shift _
  have house_pow_le_pow_house : ∀ m, (is_annihilated_by_ad ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      companion_matrix_hensel_lift_main_2_3 n (normalized_derivative_hensel_lift_main_2 n g) ^ m := fun m => by
    rw [Matrix.map_pow, h_shifted_threshold, _root_.smul_pow]
  let block_count_matrix : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G (m + k)) • is_annihilated_by_ad ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have h_det_eq : block_count_matrix.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (companion_matrix_hensel_lift_main_2_3 n (normalized_derivative_hensel_lift_main_2 n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [block_count_matrix]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply, Matrix.sum_apply,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have pm_intertwining_2 := congrFun (congrFun (house_pow_le_pow_house m) i) j
    rw [Matrix.map_apply] at pm_intertwining_2
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, pm_intertwining_2, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, arithmetic_identity_n_m hm', pow_add, pow_add, pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have prod_in_weight_submodule : ∀ i j, bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (block_count_matrix i j) := by
    intro i j
    simp only [block_count_matrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := order_bound_sum (Finset.range (n + 2)) _ fun m hm => poly_degree_monotone_algebraic_independence_bounding (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (power_constant (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (height_C_polynomial_l1_norm_height (g := 2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_)) (approx_comap_prop (m + k)))
        (height_matrix_power range_bdd_above m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := height_charpoly_coeff_rational _ block_count_matrix h_det_eq prod_in_weight_submodule i
  simpa [hasse_charpoly] using this

theorem height_subresultant_coeff_simplified {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, divisibility_with_height_def D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    divisibility_with_height_def D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D)) ((hasse_charpoly n k g).coeff i) := by
  refine (height_subresultant_coeff hD hk hg hc hxs i).mono ?_
  have h_n_le_d : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
  have key : D * (x + (n + 1) * (x + 1)) +
      ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n) ≤
      12 * (n + 1) * (s + D) := by nlinarith
  calc _ = n * (D * (x + (n + 1) * (x + 1)) +
        ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n)) := by ring
    _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
    _ = _ := by ring

theorem height_root_bound_height_bounds_2 {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, divisibility_with_height_def D x s (g.coeff i)) →
    ∀ q ∈ hasse_derivative_list n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      divisibility_with_height_def D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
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
      · have : 1 ≤ 13 ^ n * 13 * ((n + 1) * n.factorial) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc s ≤ 1 * (s + D) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ this
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hasse_derivative_list] at hq
      obtain ⟨x', hx', h'⟩ := height_root_bound_height_bounds_2 hD0 n (x + 1) (D + s) (normalized_derivative_hensel_lift_main_2 n g) h_adjoin_divisibility
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (height_resultant_coeff hdvd hg hc) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h5 : 2 ≤ (n + 1) ^ 2 := by nlinarith
        have h4 : x + 1 + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith [Nat.mul_le_mul_right (x + 1) h5]
        calc x' + 1 ≤ n.factorial ^ 2 * (x + 1 + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (D + s + D) ≤ 13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by
              have h5 : 2 ≤ 13 * (n + 1) ^ 2 := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s + D) h5])
          _ = _ := by ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
      have h_n_le_d : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := height_root_bound_height_bounds_2 hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (hasse_charpoly n k g) h_adjoin_divisibility (total_degree_bounds.charpoly_natDegree_le_n _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (height_subresultant_coeff_simplified hD0 hdvd hk' hg hc hxs) q hq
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
end bounded_height_framework_2.One
