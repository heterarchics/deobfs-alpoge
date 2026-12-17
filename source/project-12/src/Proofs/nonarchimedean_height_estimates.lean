import Proofs.normalized_height_bound

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

namespace main_theorem_6

open AdmissibleAbsValues in
theorem admissible_D_bound {K : Type} [Field K] [AdmissibleAbsValues K] {ι ι' : Type} [Finite ι]
    [Finite ι'] (x : ι → K) (y : ι' → K) (hx : x ≠ 0) (C : ℝ) (hC : 1 ≤ C)
    (gauss_theta_result : ∀ v ∈ archAbsVal (K := K), ∀ j, v (y j) ≤ C * ⨆ i, v (x i))
    (hna : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (y j) ≤ ⨆ i, v (x i)) :
    logHeight y ≤ totalWeight K * Real.log C + logHeight x := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h1 : 0 ≤ Real.log C := Real.log_nonneg hC
    have h2 := logHeight_nonneg x
    simp only [logHeight_zero]
    positivity
  have : Nonempty ι' := (Function.ne_iff.mp hy).nonempty
  have hle : mulHeight y ≤ C ^ totalWeight K * mulHeight x := by
    rw [mulHeight_eq hy, mulHeight_eq hx, ← mul_assoc]
    have hA : (archAbsVal.map fun v ↦ ⨆ j, v (y j)).prod ≤
        C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod := by
      have e : C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod =
          (archAbsVal.map fun v ↦ C * ⨆ i, v (x i)).prod := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, totalWeight]
      rw [e]
      exact Multiset.prod_map_le_prod_map₀ _ _
        (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
        fun v boolean_component_weight ↦ ciSup_le fun j ↦ gauss_theta_result v boolean_component_weight j
    have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (y j) ≤
        ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i) :=
      finprod_le_finprod₀ (by fun_prop (disch := assumption))
        (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _) (by fun_prop (disch := assumption))
        fun v ↦ ciSup_le fun j ↦ hna v.val v.prop j
    gcongr
    · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
    · exact mul_nonneg (by positivity)
        (Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
  have h_aeval_eq_2 : 0 < C := by linarith
  simp only [logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight y) ≤ Real.log (C ^ totalWeight K * mulHeight x) :=
        Real.log_le_log (mulHeight_pos y) hle
    _ = totalWeight K * Real.log C + Real.log (mulHeight x) := by
        rw [Real.log_mul (by positivity) (mulHeight_ne_zero x), Real.log_pow]

theorem absval_pair_sup_equals_max {K : Type} [Field K] (v : AbsoluteValue K ℝ) (x : K) :
    ⨆ i, v (![x, 1] i) = max (v x) 1 := by
  apply le_antisymm
  · refine ciSup_le fun i ↦ ?_
    fin_cases i <;> simp
  · refine max_le ?_ ?_
    · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp)
    · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp)

theorem Top_H_cancel {A B u : ℝ} {D : ℕ} (hD : 1 ≤ D) (hu : 0 < u) (h : A * u ^ D ≤ B * u ^ (D - 1)) :
    A * u ≤ B := by
  have e : u ^ D = u * u ^ (D - 1) := by rw [← pow_succ']; congr 1; omega
  rw [e, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos hu _)

theorem valuation_p2_bound {M t u : ℝ} {i j D : ℕ} (hM : 1 ≤ M) (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ M) (hu : M ≤ u)
    (hij : i + j ≤ D) (hj : j < D) : t ^ i * u ^ j ≤ M * u ^ (D - 1) := by
  have h1 : t ^ i ≤ M ^ (D - j) :=
    (pow_le_pow_left₀ height_of_finite_family_nonneg ht i).trans (pow_le_pow_right₀ hM (by omega))
  have h2 : M ^ (D - j) = M * M ^ (D - 1 - j) := by rw [← pow_succ']; congr 1; omega
  have h3 : M ^ (D - 1 - j) ≤ u ^ (D - 1 - j) := pow_le_pow_left₀ (by linarith) hu _
  have h4 : u ^ (D - 1 - j) * u ^ j = u ^ (D - 1) := by rw [← pow_add]; congr 1; omega
  have hu0 : 0 ≤ u := by linarith
  calc t ^ i * u ^ j ≤ M * M ^ (D - 1 - j) * u ^ j := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hu0 _)
    _ ≤ M * u ^ (D - 1 - j) * u ^ j := by gcongr
    _ = M * u ^ (D - 1) := by rw [mul_assoc, h4]

end main_theorem_6

namespace main_theorem_6

theorem nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v) (z : ℤ) :
    v (z : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a ↦ v.map_neg a) boolean_component_weight

theorem int_absval_le_nat_abs {K : Type} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z : K) ≤ (z.natAbs : ℝ) := by
  rw [← v.apply_natAbs_eq]
  exact_mod_cast v.apply_nat_le_self z.natAbs

theorem aeval_two_var_expansion_nonarchimedean_height_estimates_3 {K : Type} [Field K] (Ψ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    aeval ![x, y] Ψ = ∑ m ∈ Ψ.support, (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Fin.prod_univ_two]

theorem mono {Ψ : MvPolynomial (Fin 2) ℤ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Ψ.support)
    (kernel_nonzero_3 : m ≠ Finsupp.single 1 Ψ.totalDegree) :
    m 0 + m 1 ≤ Ψ.totalDegree ∧ m 1 < Ψ.totalDegree := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  refine ⟨h, lt_of_le_of_ne (by omega) fun h1 ↦ kernel_nonzero_3 ?_⟩
  ext i
  fin_cases i <;> simp <;> omega

theorem leading_coeff_isolate {K : Type} [Field K] (Ψ : MvPolynomial (Fin 2) ℤ) (x y : K)
    (h0 : aeval ![x, y] Ψ = 0) (ha : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0) :
    (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) * y ^ Ψ.totalDegree =
      -∑ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
        (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) := by
  have hs := aeval_two_var_expansion_nonarchimedean_height_estimates_3 Ψ x y
  rw [h0, ← Finset.add_sum_erase _ _ (MvPolynomial.mem_support_iff.mpr ha)] at hs
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, one_ne_zero, ite_false, pow_zero,
    one_mul] at hs
  linear_combination -hs

theorem nonarchimedean_leading_coeff_bound {K : Type} [Field K] (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v)
    (Ψ : MvPolynomial (Fin 2) ℤ) (x y : K) (h0 : aeval ![x, y] Ψ = 0) (hD : 1 ≤ Ψ.totalDegree)
    (ha : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0) :
    v ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) * y) ≤ max (v x) 1 := by
  have hM : 1 ≤ max (v x) 1 := le_max_right _ _
  rw [map_mul]
  rcases le_or_gt (v y) (max (v x) 1) with hy | hy
  · calc _ ≤ 1 * max (v x) 1 := mul_le_mul (nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v boolean_component_weight _) hy (v.nonneg _) zero_le_one
      _ = _ := one_mul _
  refine Top_H_cancel hD (by linarith) ?_
  rw [← map_pow, ← map_mul, leading_coeff_isolate Ψ x y h0 ha, AbsoluteValue.map_neg]
  refine boolean_component_weight.apply_sum_le.trans (Real.iSup_le (fun m ↦ ?_) (by positivity))
  obtain ⟨hm1, exponential_inverse_for_level_two⟩ := mono (Finset.mem_of_mem_erase m.2) (Finset.ne_of_mem_erase m.2)
  rw [map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * (max (v x) 1 * v y ^ (Ψ.totalDegree - 1)) :=
        mul_le_mul (nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v boolean_component_weight _)
          (valuation_p2_bound hM (v.nonneg _) (le_max_left _ _) hy.le hm1 exponential_inverse_for_level_two) (by positivity) zero_le_one
    _ = _ := one_mul _

theorem leading_coeff_bound_with_power_of_two {K : Type} [Field K] (v : AbsoluteValue K ℝ) (n : ℕ)
    (Ψ : MvPolynomial (Fin 2) ℤ) (hΨ : main_estimates_and_descent n Ψ) (x y : K) (h0 : aeval ![x, y] Ψ = 0)
    (hD : 1 ≤ Ψ.totalDegree) (ha : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0) :
    v ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) * y) ≤ 2 ^ n * max (v x) 1 := by
  have hM : 1 ≤ max (v x) 1 := le_max_right _ _
  have hS : (∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℝ)) ≤ 2 ^ n := by exact_mod_cast hΨ.2
  have hmem := MvPolynomial.mem_support_iff.mpr ha
  rw [map_mul]
  rcases le_or_gt (v y) (max (v x) 1) with hy | hy
  · have h1 : v (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) ≤ 2 ^ n :=
      (int_absval_le_nat_abs v _).trans <| (Finset.single_le_sum (fun m _ ↦ by positivity) hmem).trans hS
    exact mul_le_mul h1 hy (v.nonneg _) (by positivity)
  refine Top_H_cancel hD (by linarith) ?_
  rw [← map_pow, ← map_mul, leading_coeff_isolate Ψ x y h0 ha, AbsoluteValue.map_neg]
  refine (v.sum_le _ _).trans ?_
  have hT : ∀ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
      v ((Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1)) ≤
        ((Ψ.coeff m).natAbs : ℝ) * (max (v x) 1 * v y ^ (Ψ.totalDegree - 1)) := by
    intro m hm
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := mono (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul (int_absval_le_nat_abs v _)
      (valuation_p2_bound hM (v.nonneg _) (le_max_left _ _) hy.le hm1 exponential_inverse_for_level_two) (by positivity) (by positivity)
  refine (Finset.sum_le_sum hT).trans ?_
  rw [← Finset.sum_mul, mul_assoc (2 ^ n : ℝ)]
  have hsub := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ ((Ψ.coeff m).natAbs : ℝ))
    (Finset.erase_subset (Finsupp.single 1 Ψ.totalDegree) Ψ.support)
    (fun _ _ _ ↦ by positivity)).trans hS
  exact mul_le_mul_of_nonneg_right hsub (by positivity)

end main_theorem_6

namespace main_theorem_6

theorem top_poly_leading_coeff_match (Ψ : MvPolynomial (Fin 2) ℤ) :
    (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
  unfold top
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff,
    Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
  · simp [coeff_homogeneousComponent, Fin.prod_univ_two]
  · intro m hm kernel_nonzero_3
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with total_coeff_degree
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at total_coeff_degree
      have h1 : m 1 ≠ Ψ.totalDegree := by
        intro h1
        apply kernel_nonzero_3
        ext i
        fin_cases i <;> simp <;> omega
      simp [Polynomial.coeff_X_pow, Ne.symm h1]
    · exact absurd rfl hm
  · intro h
    rw [MvPolynomial.notMem_support_iff] at h
    simp [h]

theorem irreducible_implies_degree_ge_one (Ψ : MvPolynomial (Fin 2) ℤ) (h : Irreducible (map (Int.castRingHom ℚ) Ψ)) :
    1 ≤ Ψ.totalDegree := by
  by_contra h0
  have k_nonneg : Ψ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at k_nonneg
  rw [k_nonneg, map_C] at h
  rcases eq_or_ne ((Int.castRingHom ℚ) (Ψ.coeff 0)) 0 with h1 | h1
  · rw [h1, C_0] at h
    exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr h1).map C)

theorem separable_top_nonzero_leading_coeff (Ψ : MvPolynomial (Fin 2) ℤ) (h1 : (top Ψ).natDegree = Ψ.totalDegree)
    (h2 : (top Ψ).Separable) : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by
  intro h
  have hl : (top Ψ).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h2.ne_zero
  rw [Polynomial.leadingCoeff, h1, top_poly_leading_coeff_match, h, Int.cast_zero] at hl
  exact hl rfl

end main_theorem_6

namespace main_theorem_6

theorem univariate_root_leading_coeff_identity {K : Type} [Field K] (f : Polynomial ℤ) (x : K) (h0 : Polynomial.aeval x f = 0) :
    (f.leadingCoeff : K) * x ^ f.natDegree =
      -∑ i ∈ Finset.range f.natDegree, (f.coeff i : K) * x ^ i := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ] at h0
  simp only [zsmul_eq_mul] at h0
  rw [Polynomial.leadingCoeff]
  linear_combination h0

theorem nonzero_poly_root_implies_positive_degree {K : Type} [Field K] [CharZero K] (f : Polynomial ℤ) (hf : f ≠ 0) (x : K)
    (h0 : Polynomial.aeval x f = 0) : 1 ≤ f.natDegree := by
  by_contra h
  have h1 : f.natDegree = 0 := by omega
  have hc : f.coeff 0 ≠ 0 := by
    have := Polynomial.leadingCoeff_ne_zero.mpr hf
    rwa [Polynomial.leadingCoeff, h1] at this
  rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.aeval_C] at h0
  simp only [eq_intCast, Int.cast_eq_zero] at h0
  exact hc h0

theorem nonarchimedean_root_leading_coeff_bound_nonarchimedean_height_estimates_3 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v)
    (f : Polynomial ℤ) (x : K) (h0 : Polynomial.aeval x f = 0) (hm : 1 ≤ f.natDegree) :
    v ((f.leadingCoeff : K) * x) ≤ 1 := by
  rw [map_mul]
  rcases le_or_gt (v x) 1 with hx | hx
  · calc _ ≤ 1 * 1 := mul_le_mul (nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v boolean_component_weight _) hx (v.nonneg _) zero_le_one
      _ = 1 := one_mul _
  refine Top_H_cancel (B := 1) hm (by linarith) ?_
  rw [← map_pow, ← map_mul, univariate_root_leading_coeff_identity f x h0, AbsoluteValue.map_neg, one_mul]
  refine boolean_component_weight.apply_sum_le.trans (Real.iSup_le (fun i ↦ ?_) (by positivity))
  have hi := Finset.mem_range.mp i.2
  rw [map_mul, map_pow]
  calc _ ≤ 1 * v x ^ (f.natDegree - 1) :=
        mul_le_mul (nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v boolean_component_weight _) (pow_le_pow_right₀ hx.le (by omega)) (by positivity)
          zero_le_one
    _ = _ := one_mul _

theorem root_leading_coeff_sum_bound {K : Type} [Field K] (v : AbsoluteValue K ℝ) (f : Polynomial ℤ) (x : K)
    (h0 : Polynomial.aeval x f = 0) (hm : 1 ≤ f.natDegree) :
    v ((f.leadingCoeff : K) * x) ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) := by
  have hlead : ((f.leadingCoeff).natAbs : ℝ) ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ ((f.coeff i).natAbs : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.self_mem_range_succ _)
  rw [map_mul]
  rcases le_or_gt (v x) 1 with hx | hx
  · calc _ ≤ (∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ)) * 1 :=
          mul_le_mul ((int_absval_le_nat_abs v _).trans hlead) hx (v.nonneg _) (by positivity)
      _ = _ := mul_one _
  refine Top_H_cancel hm (by linarith) ?_
  rw [← map_pow, ← map_mul, univariate_root_leading_coeff_identity f x h0, AbsoluteValue.map_neg]
  refine (v.sum_le _ _).trans ?_
  have hT : ∀ i ∈ Finset.range f.natDegree, v ((f.coeff i : K) * x ^ i) ≤
      ((f.coeff i).natAbs : ℝ) * v x ^ (f.natDegree - 1) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [map_mul, map_pow]
    exact mul_le_mul (int_absval_le_nat_abs v _) (pow_le_pow_right₀ hx.le (by omega)) (by positivity)
      (by positivity)
  refine (Finset.sum_le_sum hT).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ ((f.coeff i).natAbs : ℝ))
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ _ _ ↦ by positivity)

theorem log2_le_level (n : ℕ) : Real.log (3 * 4 ^ n) ≤ 3 * n + 2 := by
  have h1 : (3 : ℝ) * 4 ^ n ≤ 2 ^ (3 * n + 2) := by
    have e : (2 : ℝ) ^ (3 * n + 2) = 4 * 8 ^ n := by rw [pow_add, pow_mul]; ring
    rw [e]
    have : (4 : ℝ) ^ n ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
  calc Real.log (3 * 4 ^ n) ≤ Real.log (2 ^ (3 * n + 2)) := Real.log_le_log (by positivity) h1
    _ = ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((3 * n + 2 : ℕ) : ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ = 3 * n + 2 := by push_cast; ring

theorem quadratic_times_fib_le_pow_two (n : ℕ) (hn : 1 ≤ n) : (6 * n ^ 2 + 1) * param_b_n_k_exp n ≤ 2 ^ polynomial_seventh_power_bound n := by
  have h1 : 6 * n ^ 2 + 1 ≤ 2 ^ (6 * n ^ 2) := Nat.lt_two_pow_self
  have h2 : 6 * n ^ 2 + (5 * n + 5) ^ 2 ≤ polynomial_seventh_power_bound n := by
    have a1 : n ≤ n ^ 3 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    have a2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    have a3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    have a_le_t_minus_invR_times_J_with_Q : (9 * n) ^ 3 ≤ (9 * n) ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have ackermann_bound_by_A : (9 * n) ^ 3 = 729 * n ^ 3 := by ring
    have iterate_ack_four_le_ack_six : (5 * n + 5) ^ 2 = 25 * n ^ 2 + 50 * n + 25 := by ring
    unfold polynomial_seventh_power_bound
    omega
  unfold param_b_n_k_exp
  calc (6 * n ^ 2 + 1) * 2 ^ (5 * n + 5) ^ 2 ≤ 2 ^ (6 * n ^ 2) * 2 ^ (5 * n + 5) ^ 2 :=
        Nat.mul_le_mul_right _ h1
    _ = 2 ^ (6 * n ^ 2 + (5 * n + 5) ^ 2) := (pow_add _ _ _).symm
    _ ≤ 2 ^ polynomial_seventh_power_bound n := Nat.pow_le_pow_right (by norm_num) h2

end main_theorem_6

namespace main_theorem_6

theorem log_height_frame_bound {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (h : Frame n Ψ c s b x y) :
    logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2 : ℝ) := by
  obtain ⟨hsize, hirr, hinf, -, -, existence_special_eigenvector⟩ := h
  obtain ⟨log_height_div, hs, h0⟩ := existence_special_eigenvector
  have hD := irreducible_implies_degree_ge_one Ψ hirr
  have ha := separable_top_nonzero_leading_coeff Ψ hinf.1 hinf.2.1
  set a : ℤ := Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) with a_norm_sq
  have ha0 : (a : F) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hb : b ≠ 0 := by
    have := log_height_div.2.1 0
    rw [hs 0] at this
    exact left_ne_zero_of_mul this
  set w : Fin 4 → F := fun i ↦ linear_2 c (a : F) (a * x) (a * y) i with hw
  have theta_series_eq : s = (b / a) • w := by
    funext i
    simp only [hs i, hw, linear_2, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hx1 : (![x, 1] : Fin 2 → F) ≠ 0 := by
    intro h1
    have := congrFun h1 1
    simp at this
  have h_deg : ∀ i j, ((c i j).natAbs : ℝ) ≤ 2 ^ n := fun i j ↦ by exact_mod_cast hsize.2 i j
  have haS : (a.natAbs : ℝ) ≤ 2 ^ n := by
    have hS : (∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℝ)) ≤ 2 ^ n := by
      exact_mod_cast hsize.1.2
    exact (Finset.single_le_sum (f := fun m ↦ ((Ψ.coeff m).natAbs : ℝ)) (fun m _ ↦ by positivity)
      (MvPolynomial.mem_support_iff.mpr ha)).trans hS
  have hC : (1 : ℝ) ≤ 3 * 4 ^ n := by
    have := one_le_pow₀ (M₀ := ℝ) (a := 4) (by norm_num) (n := n)
    linarith
  have key := admissible_D_bound ![x, 1] w hx1 (3 * 4 ^ n) hC ?gauss_theta_result ?hna
  case gauss_theta_result =>
    intro v _ j
    rw [absval_pair_sup_equals_max]
    have hM : 1 ≤ max (v x) 1 := le_max_right _ _
    have e1 : v (a : F) ≤ 2 ^ n * max (v x) 1 :=
      ((int_absval_le_nat_abs v a).trans haS).trans (le_mul_of_one_le_right (by positivity) hM)
    have e2 : v ((a : F) * x) ≤ 2 ^ n * max (v x) 1 := by
      rw [map_mul]
      exact mul_le_mul ((int_absval_le_nat_abs v a).trans haS) (le_max_left _ _) (v.nonneg _) (by positivity)
    have ratio_bilinear_derivation_difference : v ((a : F) * y) ≤ 2 ^ n * max (v x) 1 := leading_coeff_bound_with_power_of_two v n Ψ hsize.1 x y h0 hD ha
    have t : ∀ k (z : F), v z ≤ 2 ^ n * max (v x) 1 →
        v ((c j k : F) * z) ≤ 2 ^ n * (2 ^ n * max (v x) 1) := fun k z hz ↦ by
      rw [map_mul]
      exact mul_le_mul ((int_absval_le_nat_abs v _).trans (h_deg j k)) hz (v.nonneg _) (by positivity)
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    show v (linear_2 c (a : F) (a * x) (a * y) j) ≤ _
    unfold linear_2
    refine ((v.add_le _ _).trans (add_le_add (v.add_le _ _) le_rfl)).trans ?_
    rw [show (3 : ℝ) * 4 ^ n * max (v x) 1 = 2 ^ n * (2 ^ n * max (v x) 1) +
      2 ^ n * (2 ^ n * max (v x) 1) + 2 ^ n * (2 ^ n * max (v x) 1) by rw [h4]; ring]
    exact add_le_add (add_le_add (t 0 _ e1) (t 1 _ e2)) (t 2 _ ratio_bilinear_derivation_difference)
  case hna =>
    intro v boolean_component_weight j
    have hv' : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v boolean_component_weight
    rw [absval_pair_sup_equals_max]
    have hM : 1 ≤ max (v x) 1 := le_max_right _ _
    have e1 : v ((c j 0 : F) * a) ≤ max (v x) 1 := by
      rw [map_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v hv' _) (nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v hv' _) (v.nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact hM
    have e2 : v ((c j 1 : F) * (a * x)) ≤ max (v x) 1 := by
      rw [map_mul, map_mul]
      calc _ ≤ 1 * (1 * max (v x) 1) :=
            mul_le_mul (nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v hv' _) (mul_le_mul (nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v hv' _) (le_max_left _ _)
              (v.nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = _ := by ring
    have ratio_bilinear_derivation_difference : v ((c j 2 : F) * (a * y)) ≤ max (v x) 1 := by
      rw [map_mul]
      calc _ ≤ 1 * max (v x) 1 :=
            mul_le_mul (nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v hv' _) (nonarchimedean_leading_coeff_bound v hv' Ψ x y h0 hD ha) (v.nonneg _) zero_le_one
        _ = _ := one_mul _
    show v (linear_2 c (a : F) (a * x) (a * y) j) ≤ _
    unfold linear_2
    exact (hv' _ _).trans (max_le ((hv' _ _).trans (max_le e1 e2)) ratio_bilinear_derivation_difference)
  rw [theta_series_eq, logHeight_smul_eq_logHeight _ (div_ne_zero hb ha0), logHeight₁_eq_logHeight]
  rw [totalWeight_eq_finrank] at key
  have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
  linarith [mul_le_mul_of_nonneg_left (log2_le_level n) hd]

theorem height_bound_from_bounded_coefficient_polynomial {F : Type} [Field F] [NumberField F] (n : ℕ) (hn : 1 ≤ n) (f : Polynomial ℤ)
    (hf : choice_admissibility n f) (x : F) (h0 : Polynomial.aeval x f = 0) : ht x ≤ polynomial_seventh_power_bound n := by
  obtain ⟨hsep, total_coeff_degree, h_deg⟩ := hf
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hsep
    exact Polynomial.not_separable_zero hsep
  have hm := nonzero_poly_root_implies_positive_degree f rational_in_zmultiples_implies_zero x h0
  have hlead : ((f.leadingCoeff).natAbs : ℝ) ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ ((f.coeff i).natAbs : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.self_mem_range_succ _)
  have hS1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) :=
    le_trans (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr rational_in_zmultiples_implies_zero)))
      hlead
  have hla : (f.leadingCoeff : F) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr rational_in_zmultiples_implies_zero)
  have house_one_le_one_house_function_and_theta_polynomials : (![1] : Fin 1 → F) ≠ 0 := by
    intro h1
    have := congrFun h1 0
    simp at this
  have key := admissible_D_bound (![1] : Fin 1 → F) ((f.leadingCoeff : F) • ![x, 1]) house_one_le_one_house_function_and_theta_polynomials _ hS1 ?gauss_theta_result ?hna
  case gauss_theta_result =>
    intro v _ j
    have hsup : ⨆ i, v ((![1] : Fin 1 → F) i) = 1 := by simp
    rw [hsup, mul_one]
    fin_cases j
    · simpa using root_leading_coeff_sum_bound v f x h0 hm
    · simpa using (int_absval_le_nat_abs v _).trans hlead
  case hna =>
    intro v boolean_component_weight j
    have hv' : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v boolean_component_weight
    have hsup : ⨆ i, v ((![1] : Fin 1 → F) i) = 1 := by simp
    rw [hsup]
    fin_cases j
    · simpa using nonarchimedean_root_leading_coeff_bound_nonarchimedean_height_estimates_3 v hv' f x h0 hm
    · simpa using nonarchimedean_int_absval_le_one_nonarchimedean_height_estimates_3 v hv' _
  rw [logHeight_smul_eq_logHeight _ hla, logHeight_eq_zero_of_subsingleton (![1] : Fin 1 → F),
    add_zero,
    totalWeight_eq_finrank] at key
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) ≤
      (6 * n ^ 2 + 1 : ℕ) * (param_b_n_k_exp n : ℝ) := by
    have hc : ∀ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ) ≤ param_b_n_k_exp n := by
      intro i _
      have : ((f.coeff i).natAbs : ℤ) ≤ param_b_n_k_exp n := by rw [Int.natCast_natAbs]; exact h_deg i
      exact_mod_cast this
    refine (Finset.sum_le_sum hc).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    gcongr
  have house_pow_le_pow_house : ((6 * n ^ 2 + 1 : ℕ) : ℝ) * (param_b_n_k_exp n : ℝ) ≤ 2 ^ polynomial_seventh_power_bound n := by
    exact_mod_cast quadratic_times_fib_le_pow_two n hn
  have nonvanishing_log_representation : Real.log (∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i).natAbs : ℝ)) ≤
      polynomial_seventh_power_bound n := by
    calc _ ≤ Real.log (2 ^ polynomial_seventh_power_bound n) := Real.log_le_log (by linarith) (hsum.trans house_pow_le_pow_house)
      _ = polynomial_seventh_power_bound n * Real.log 2 := by rw [Real.log_pow]
      _ ≤ polynomial_seventh_power_bound n * 1 := by gcongr; linarith [Real.log_two_lt_d9]
      _ = polynomial_seventh_power_bound n := mul_one _
  unfold ht
  rw [logHeight₁_eq_logHeight, div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation hd.le]

end main_theorem_6

theorem main_theorem_6 : simultaneous_height_bounds := by
  intro F _ _ n Ψ c s b x y h
  refine ⟨main_theorem_6.log_height_frame_bound n Ψ c s b x y h, fun f hf h0 ↦ ?_⟩
  have hn : 1 ≤ n := (main_theorem_6.irreducible_implies_degree_ge_one Ψ h.irreducible_of_monic_mod_maximal).trans h.size.1.1
  exact main_theorem_6.height_bound_from_bounded_coefficient_polynomial n hn f hf x h0

end bounded_height_framework.valuation_dichotomy_main.Field
