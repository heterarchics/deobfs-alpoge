import Proofs.bivariate_poly_reduction_2

section

noncomputable section
namespace multivariate_polynomial_homogeneous.homogenization_diophantine_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

def homogenize_polynomial_diophantine_approximation_bounds_3 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)

def mv_poly_succ_equiv : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1

theorem predicate_monotone_in_bounds_diophantine_approximation_bounds_3 {d : ℕ} {β C0 C1 C0' c1_upper_bound : ℝ} (h0 : C0 ≤ C0') (h1 : C1 ≤ c1_upper_bound)
    (hF : homogeneous_squarefree_value_lower_bound d β C0 C1) : homogeneous_squarefree_value_lower_bound d β C0' c1_upper_bound := by
  intro F spectrum_map_composition_2 zmod_two_2 x y hxy nonvanishing_log_representation
  apply hF F spectrum_map_composition_2 zmod_two_2 x y hxy
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hxy (by simp [eval_two_var])
  have hL := Real.log_nonneg (full_reduction_construction_lower_bound hF0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hL]

theorem homogenize_eval_expansion_diophantine_approximation_bounds_3 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y = ∑ i ∈ f.support, f.coeff i * x ^ i * y ^ (d - i) := by
  simp [eval_two_var, homogenize_polynomial_diophantine_approximation_bounds_3, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem homogenization_eval_identity_homogenization_diophantine_bounds {K : Type*} [Field K] {d : ℕ} {f : Polynomial ℤ}
    (hd : f.natDegree ≤ d)
    (x y : ℤ) (hy : (y : K) ≠ 0) :
    ((eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : K) = (y : K) ^ d * (f.map (Int.castRingHom K)).eval
        ((x : K) / y) := by
  rw [homogenize_eval_expansion_diophantine_approximation_bounds_3, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have norm_inv_two_i_complex_le_one : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h_directed : (y : K) ^ d = (y : K) ^ i * (y : K) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' norm_inv_two_i_complex_le_one]
  rw [h_directed, div_pow]
  simp only [eq_intCast]
  field_simp

theorem homogenize_monomial_expansion (d : ℕ) (f : Polynomial ℤ) :
    homogenize_polynomial_diophantine_approximation_bounds_3 d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold homogenize_polynomial_diophantine_approximation_bounds_3
  apply Finset.sum_congr rfl
  intro i _
  first
  | rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  | simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul]

theorem homogenize_coeff (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (homogenize_polynomial_diophantine_approximation_bounds_3 d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [homogenize_monomial_expansion, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [if_neg]
    intro h
    apply hik
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  · intro hk
    have : f.coeff k = 0 := by
      by_contra h
      exact hk (Polynomial.mem_support_iff.mpr h)
    simp [this]

theorem homogenize_natDegree (d : ℕ) (f : Polynomial ℤ) : poly_coefficient_norm (homogenize_polynomial_diophantine_approximation_bounds_3 d f) = complexification_and_tensor_lift f := by
  have hinj : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub : (homogenize_polynomial_diophantine_approximation_bounds_3 d f).support ⊆
      f.support.image (fun i => Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, homogenize_monomial_expansion, coeff_sum] at hm
    obtain ⟨i, hi, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at kernel_nonzero
    split_ifs at kernel_nonzero with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl kernel_nonzero
  unfold poly_coefficient_norm complexification_and_tensor_lift
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [homogenize_coeff]

theorem homogenization_is_homogeneous_homogenization_diophantine_bounds {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    (homogenize_polynomial_diophantine_approximation_bounds_3 d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have norm_inv_two_i_complex_le_one : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul
      (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) (d - i))
  have e : 0 + i + (d - i) = d := by omega
  rwa [e] at h

theorem homogenize_map_to_Q (d : ℕ) (f : Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (homogenize_polynomial_diophantine_approximation_bounds_3 d f) =
      ∑ i ∈ f.support, C (f.coeff i : ℚ) * X 0 ^ i * X 1 ^ (d - i) := by
  simp [homogenize_polynomial_diophantine_approximation_bounds_3, map_sum]

theorem swap_vars_monomial (a : ℚ) (i j : ℕ) :
    mv_poly_succ_equiv (C a * X 0 ^ i * X 1 ^ j) = Polynomial.C (C a * X 0 ^ j) * Polynomial.X ^ i := by
  have h0 : mv_poly_succ_equiv (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : mv_poly_succ_equiv (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc : mv_poly_succ_equiv (C a) = Polynomial.C (C a) := by
    first
    | exact finSuccEquiv_C ..
    | (have h := mv_poly_succ_equiv.commutes a
       rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
       exact h)
    | simp [mv_poly_succ_equiv, finSuccEquiv_apply]
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring

theorem homogenization_squarefree_of_irreducible {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (homogenize_polynomial_diophantine_approximation_bounds_3 d f)) := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, h_p_def⟩ : ∃ P, P = mv_poly_succ_equiv
      (MvPolynomial.map (Int.castRingHom ℚ) (homogenize_polynomial_diophantine_approximation_bounds_3 d f)) :=
    ⟨_, rfl⟩
  have hP : P = ∑ i ∈ f.support, Polynomial.C
      (C (f.coeff i : ℚ) * X 0 ^ (d - i)) * Polynomial.X ^ i := by
    rw [h_p_def, homogenize_map_to_Q, map_sum]
    simp only [swap_vars_monomial]
  have hPc : ∀ k, P.coeff k = C (f.coeff k : ℚ) * X 0 ^ (d - k) := by
    intro k
    rw [hP, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ∈ f.support
    · simp [hk]
    · have : f.coeff k = 0 := by
        by_contra h
        exact hk (Polynomial.mem_support_iff.mpr h)
      simp [hk, this]
  have hfd : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr rational_in_zmultiples_implies_zero
    exact_mod_cast this
  have h_divides : P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have h_leading_coeff_eq_2 : P.leadingCoeff = C (f.coeff d : ℚ) := by
    rw [Polynomial.leadingCoeff, h_divides, hPc, Nat.sub_self, pow_zero, mul_one]
  have surj_witness : IsUnit P.leadingCoeff := by
    rw [h_leading_coeff_eq_2]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have p_eq_maximal_ideal : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, ha_def_2⟩ : ∃ A, A = mv_poly_succ_equiv a := ⟨_, rfl⟩
  have hA : P = A * A * mv_poly_succ_equiv b := by
    rw [h_p_def, hb, map_mul, map_mul, ha_def_2]
  have lex_value_group : IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ surj_witness
    exact ⟨A.leadingCoeff * (mv_poly_succ_equiv b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))) *
      (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(mv_poly_succ_equiv b).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)), by
      rw [← p_eq_maximal_ideal, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have total_coeff_degree : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (lex_value_group.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).ne_zero
  have h0 : A.natDegree = 0 := by
    rw [← total_coeff_degree]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have is_unit_a : IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply Polynomial.isUnit_C.mpr
    have : A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
    rwa [← this]
  rw [ha_def_2] at is_unit_a
  simpa using is_unit_a.map mv_poly_succ_equiv.symm

theorem homogenize_nonvanishing {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (h2 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (x y : ℤ) (hy : y ≠ 0) :
    eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y ≠ 0 := by
  intro h0
  have fr_implies_property : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h := homogenization_eval_identity_homogenization_diophantine_bounds (K := ℚ) hd.le x y fr_implies_property
  rw [h0, Int.cast_zero] at h
  have bounded_integral_power_and_root : (f.map (Int.castRingHom ℚ)).IsRoot ((x : ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ fr_implies_property)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr bounded_integral_power_and_root
  have total_coeff_degree : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, total_coeff_degree] at h1
  have : d = 1 := by exact_mod_cast h1
  omega

theorem poly_eval_expansion (f : Polynomial ℤ) (z : ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i : ℝ) * z ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

theorem root_bound_by_leading_coefficient {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) (moller_column_decomposition : 1 ≤ d) (hf : f ≠ 0)
    (hL : 1 ≤ complexification_and_tensor_lift f) {α : ℝ} (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) : |α| ≤ complexification_and_tensor_lift f := by
  by_cases h1 : |α| ≤ 1
  · linarith
  push_neg at h1
  have hdm : d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_nonzero hf
  rw [poly_eval_expansion, ← Finset.add_sum_erase _ _ hdm] at hα
  have hcd : f.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hfd : 1 ≤ |(f.coeff d : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcd
  have key : |α| ^ d ≤ (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
    calc |α| ^ d ≤ |(f.coeff d : ℝ)| * |α| ^ d := le_mul_of_one_le_left
           (pow_nonneg (abs_nonneg _) _) hfd
      _ = |(f.coeff d : ℝ) * α ^ d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i| := by
          rw [eq_neg_of_add_eq_zero_left hα, abs_neg]
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hi1 : i ≠ d := Finset.ne_of_mem_erase hi
          have norm_inv_two_i_complex_le_one : i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum : ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| ≤ complexification_and_tensor_lift f := by
    unfold complexification_and_tensor_lift
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => abs_nonneg _)
  have hpos : 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : |α| * |α| ^ (d - 1) ≤ complexification_and_tensor_lift f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos

theorem power_difference_bound_diophantine_approximation_bounds_3 {u v R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (boolean_component_weight : |v| ≤ R) :
    ∀ i : ℕ, |u ^ i - v ^ i| ≤ i * R ^ i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := power_difference_bound_diophantine_approximation_bounds_3 hR hu boolean_component_weight i
    have e : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + v ^ i * (u - v) := by ring
    have tendsto_v : |v ^ i| ≤ R ^ i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) boolean_component_weight i
    have h_ev_eq_2 : 0 ≤ R ^ i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3 : R ^ i * |u - v| ≤ R ^ i * |u - v| * R := le_mul_of_one_le_right h_ev_eq_2 hR
    rw [e]
    calc |u * (u ^ i - v ^ i) + v ^ i * (u - v)| ≤ |u| * |u ^ i - v ^ i| + |v ^ i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R ^ i * |u - v|) + R ^ i * |u - v| :=
          add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right tendsto_v (abs_nonneg _))
      _ ≤ ((i + 1 : ℕ) : ℝ) * R ^ (i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]

theorem poly_eval_lipschitz_bound {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) {u v R : ℝ} (hR : 1 ≤ R)
    (hu : |u| ≤ R) (boolean_component_weight : |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * complexification_and_tensor_lift f * R ^ d * |u - v| := by
  rw [poly_eval_expansion, poly_eval_expansion, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have norm_inv_two_i_complex_le_one : i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u ^ i - v ^ i| ≤ i * R ^ i * |u - v| := power_difference_bound_diophantine_approximation_bounds_3 hR hu boolean_component_weight i
          _ ≤ d * R ^ d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast norm_inv_two_i_complex_le_one) (pow_le_pow_right₀ hR norm_inv_two_i_complex_le_one)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * complexification_and_tensor_lift f * R ^ d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold complexification_and_tensor_lift
        ring

theorem auxiliary_growth_inequality {d : ℕ} {β C0 C1 A B : ℝ} (hd : 3 ≤ d) (hβ : 0 < β)
    (h_le_min : β ≤ d - Real.sqrt (2 * d)) (valuation_compat_2 : 0 ≤ C0) (spectrum_map_comp : 0 ≤ C1)
    (hA : 4 * (d : ℝ) ≤ A * β) (hB : 4 * ((d : ℝ) + 1) ≤ B * β) (hF : homogeneous_squarefree_value_lower_bound d β C0 C1) :
    irreducible_univariate_root_rational_approx_bound d β (C0 + A + 4) (C1 + B) := by
  intro f hfd hirr α hα x y hy nonvanishing_log_representation
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have finrank_pos_2 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hF0 : eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y ≠ 0 := homogenize_nonvanishing hfd
      (by omega) hirr x y hy.ne'
  have hLc : poly_coefficient_norm (homogenize_polynomial_diophantine_approximation_bounds_3 d f) = complexification_and_tensor_lift f := homogenize_natDegree d f
  have complexification_tensor_lift : 1 ≤ complexification_and_tensor_lift f := by
    rw [← hLc]
    apply full_reduction_construction_lower_bound
    intro h
    apply hF0
    rw [h]
    simp [eval_two_var]
  have h_log_discr : 0 ≤ Real.log (complexification_and_tensor_lift f) := Real.log_nonneg complexification_tensor_lift
  have h_poly_coeff_nonneg : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have log_height_eq : 4 + A + B * Real.log (complexification_and_tensor_lift f) ≤ Real.log y := by
    nlinarith [mul_nonneg spectrum_map_comp h_log_discr]
  have hy1 : (1 : ℝ) < y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hY.le hc
    nlinarith [mul_nonneg hB0 h_log_discr]
  by_cases h1 : 1 ≤ |α - x / y|
  · have hs : 0 < Real.sqrt (2 * d) + 2 * β := by positivity
    calc (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hy1 (by linarith)
      _ ≤ |α - x / y| := h1
  push_neg at h1
  have h_eval_zero : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have top_val_lt_top : |α| ≤ complexification_and_tensor_lift f := root_bound_by_leading_coefficient hfd (by omega) rational_in_zmultiples_implies_zero complexification_tensor_lift h_eval_zero
  have hrR : |(x : ℝ) / y| ≤ complexification_and_tensor_lift f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := poly_eval_lipschitz_bound hfd (by linarith : (1 : ℝ) ≤ complexification_and_tensor_lift f + 1) hrR
      (by linarith : |α| ≤ complexification_and_tensor_lift f + 1)
  rw [h_eval_zero, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have boolean_component_weight := homogenization_eval_identity_homogenization_diophantine_bounds (K := ℝ) hfd.le x y hY.ne'
  have moller_remainder : |((eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * |α - x / y|) := by
    rw [boolean_component_weight, abs_mul, abs_pow, abs_of_pos hY]
    exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)
  have hM : (y : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
    rw [abs_of_pos hY]
    exact le_max_right _ _
  have h_nilpotent_2 : C0 + C1 * Real.log (poly_coefficient_norm (homogenize_polynomial_diophantine_approximation_bounds_3 d f)) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    rw [hLc]
    have := Real.log_le_log hY hM
    nlinarith [mul_nonneg hB0 h_log_discr]
  have ideal_restriction_norm_bound := hF (homogenize_polynomial_diophantine_approximation_bounds_3 d f) (homogenization_is_homogeneous_homogenization_diophantine_bounds hfd.le)
    (homogenization_squarefree_of_irreducible hfd hirr) x y hF0 h_nilpotent_2
  have tau_im_bound : (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) ≤
      (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) :=
    Real.rpow_le_rpow hY.le hM (by linarith)
  have h_pow_pos_3 : 0 < complexification_and_tensor_lift f := by linarith
  have h_r_nonneg : 0 < complexification_and_tensor_lift f + 1 := by linarith
  have abs_norm_pos_2 : 0 < (d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d := mul_pos (mul_pos finrank_pos_2 h_pow_pos_3)
      (pow_pos h_r_nonneg d)
  have log_le_id_2 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos finrank_pos_2
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h_log_pow_eq : Real.log (complexification_and_tensor_lift f + 1) ≤ 1 + Real.log (complexification_and_tensor_lift f) := by
    have h2 : complexification_and_tensor_lift f + 1 ≤ 2 * complexification_and_tensor_lift f := by linarith
    have := Real.log_le_log h_r_nonneg h2
    rw [Real.log_mul two_ne_zero h_pow_pos_3.ne'] at this
    linarith
  have log_k_nonneg : Real.log ((d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d) ≤ 2 * d - 1 + (d + 1) * Real.log
      (complexification_and_tensor_lift f) := by
    rw [Real.log_mul (mul_pos finrank_pos_2 h_pow_pos_3).ne' (pow_ne_zero _ h_r_nonneg.ne'),
      Real.log_mul finrank_pos_2.ne' h_pow_pos_3.ne', Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left h_log_pow_eq finrank_pos_2.le]
  have log_beta_nonneg : 2 * d - 1 + (d + 1) * Real.log (complexification_and_tensor_lift f) ≤ β * Real.log y := by
    nlinarith [mul_le_mul_of_nonneg_left log_height_eq hβ.le, mul_nonneg (sub_nonneg.mpr hB) h_log_discr,
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) h_log_discr]
  have key : (d : ℝ) * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d ≤ (y : ℝ) ^ β := by
    rw [← Real.log_le_log_iff abs_norm_pos_2 (Real.rpow_pos_of_pos hY β), Real.log_rpow hY]
    linarith
  have exp_nilpotent_intertiner : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) =
      (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    ring
  have hpos : 0 < (y : ℝ) ^ d * (y : ℝ) ^ β := mul_pos (pow_pos hY d) (Real.rpow_pos_of_pos hY β)
  have hfin : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) <
      |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by
    rw [exp_nilpotent_intertiner]
    calc (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β)
        ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := tau_im_bound
      _ < |((eval_two_var (homogenize_polynomial_diophantine_approximation_bounds_3 d f) x y : ℤ) : ℝ)| := ideal_restriction_norm_bound
      _ ≤ (y : ℝ) ^ d * (d * complexification_and_tensor_lift f * (complexification_and_tensor_lift f + 1) ^ d * |α - x / y|) := moller_remainder
      _ ≤ (y : ℝ) ^ d * ((y : ℝ) ^ β * |α - x / y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key (abs_nonneg _))
              (pow_nonneg hY.le _)
      _ = |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by ring
  exact lt_of_mul_lt_mul_right hfin hpos.le

theorem implication_chain_instance_diophantine_approximation_bounds_3 : implication_chain_2_diophantine_approximation_bounds_3 := by
  intro hR d hd β hβ h_le_min
  obtain ⟨C0, C1, hF⟩ := hR d hd β hβ h_le_min
  have beta_ne_zero : β ≠ 0 := hβ.ne'
  refine ⟨max C0 0 + 4 * d / β + 4, max C1 0 + 4 * (d + 1) / β, ?_⟩
  exact auxiliary_growth_inequality hd hβ h_le_min (le_max_right _ _) (le_max_right _ _)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp))
    (predicate_monotone_in_bounds_diophantine_approximation_bounds_3 (le_max_left _ _) (le_max_left _ _) hF)

end multivariate_polynomial_homogeneous.homogenization_diophantine_bounds
