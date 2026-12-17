import Proofs.charpoly_mul_matrix
import Proofs.coefficient_sum_house_bound
import Proofs.adjoin_root_norm_hom

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

variable {K : Type} [Field K] [NumberField K]

private theorem house_one_eq_one_height_bound_transcendence : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

private theorem house_zero_eq_zero_height_bound_transcendence_2 : house_sum_bivariate_poly (0 : (𝓞 K)[X][X]) = 0 := by
  simp [house_sum_bivariate_poly]

private theorem gauss_norm_neg_poly (P : (𝓞 K)[X][X]) : house_sum_bivariate_poly (-P) = house_sum_bivariate_poly P := by
  simp [house_sum_bivariate_poly, house]

private theorem gauss_norm_one_poly_le_one : house_sum_bivariate_poly (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using house_sum_pow_le (1 : (𝓞 K)[X][X]) 0

private theorem house_X_pow_le_one (k : ℕ) : house_sum_bivariate_poly ((X : (𝓞 K)[X][X]) ^ k) ≤ 1 := by
  have hX : house_sum_bivariate_poly (X : (𝓞 K)[X][X]) ≤ 1 := by
    simp only [house_sum_bivariate_poly, support_X, Finset.sum_singleton, coeff_X_one]
    rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero]
    simp [house_one_eq_one_height_bound_transcendence]
  refine (house_sum_pow_le X k).trans ?_
  rw [max_eq_left hX, one_pow]

private theorem height_of_coeff_le_poly_height (P : (𝓞 K)[X][X]) (i : ℕ) : house_sum_bivariate_poly (C (P.coeff i)) ≤
    house_sum_bivariate_poly P := by
  rw [house_of_constant_poly]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support,
        house (((P.coeff i).coeff j : 𝓞 K) : K))
      (fun i _ => Finset.sum_nonneg fun j _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using iterated_house_nonneg P

private theorem norm_sub_triangle_height_bound_transcendence (P Q : (𝓞 K)[X][X]) : house_sum_bivariate_poly (P - Q) ≤
    house_sum_bivariate_poly P + house_sum_bivariate_poly Q := by
  rw [sub_eq_add_neg, ← gauss_norm_neg_poly Q]
  exact iterated_house_add_le P (-Q)

private theorem house_prod_le_prod_height_bound_transcendence {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    house_sum_bivariate_poly (∏ i ∈ s, F i) ≤ ∏ i ∈ s, house_sum_bivariate_poly (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gauss_norm_one_poly_le_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le_mul_height_bound_transcendence _ _).trans (mul_le_mul_of_nonneg_left ih (iterated_house_nonneg _))

private theorem remainder_height_bound {g : (𝓞 K)[X][X]} (hg : g.Monic) (P : (𝓞 K)[X][X]) :
    house_sum_bivariate_poly (P %ₘ g) ≤ house_sum_bivariate_poly P * (1 + house_sum_bivariate_poly g) ^ P.natDegree := by
  have h1 : 1 ≤ 1 + house_sum_bivariate_poly g := le_add_of_nonneg_right (iterated_house_nonneg g)
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hlt : P.degree < g.degree
    · rw [(modByMonic_eq_self_iff hg).mpr hlt]
      exact le_mul_of_one_le_right (iterated_house_nonneg P) (one_le_pow₀ h1)
    have integer_primitive : g.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hg.ne_zero))
    set T := C P.leadingCoeff * X ^ (P.natDegree - g.natDegree) * g with hT
    set Q := P - T with hQ
    have infimum_related_value : P %ₘ g = Q %ₘ g := by
      rw [hQ, sub_modByMonic, (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_left g _), sub_zero]
    have a_mem_q : house_sum_bivariate_poly Q ≤ house_sum_bivariate_poly P * (1 + house_sum_bivariate_poly g) := by
      have h_t_upper_bound : house_sum_bivariate_poly T ≤ house_sum_bivariate_poly P * house_sum_bivariate_poly g := by
        refine (house_mul_le_mul_height_bound_transcendence _ _).trans (mul_le_mul_of_nonneg_right ?_ (iterated_house_nonneg g))
        refine (house_mul_le_mul_height_bound_transcendence _ _).trans ?_
        calc house_sum_bivariate_poly (C P.leadingCoeff) * house_sum_bivariate_poly (X ^ (P.natDegree - g.natDegree))
            ≤ house_sum_bivariate_poly P * 1 := mul_le_mul (height_of_coeff_le_poly_height P _) (house_X_pow_le_one _)
              (iterated_house_nonneg _) (iterated_house_nonneg _)
          _ = house_sum_bivariate_poly P := mul_one _
      calc house_sum_bivariate_poly Q ≤ house_sum_bivariate_poly P + house_sum_bivariate_poly T := norm_sub_triangle_height_bound_transcendence P T
        _ ≤ house_sum_bivariate_poly P + house_sum_bivariate_poly P * house_sum_bivariate_poly g := by linarith
        _ = house_sum_bivariate_poly P * (1 + house_sum_bivariate_poly g) := by ring
    by_cases h_log_height_nonneg_2 : Q = 0
    · rw [infimum_related_value, h_log_height_nonneg_2, zero_modByMonic, house_zero_eq_zero_height_bound_transcendence_2]
      exact mul_nonneg (iterated_house_nonneg P) (pow_nonneg (zero_le_one.trans h1) _)
    have lead_coeff_ne_zero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have valuation_subring_integral_2 : T ≠ 0 := mul_ne_zero (by simpa using lead_coeff_ne_zero) hg.ne_zero
    have height_bound_result : T.natDegree = P.natDegree := by
      rw [hT, natDegree_mul (by simpa using lead_coeff_ne_zero) hg.ne_zero, natDegree_C_mul_X_pow _ _ lead_coeff_ne_zero]
      omega
    have h_leading_coeff_eq : T.leadingCoeff = P.leadingCoeff := by
      simp [hT, hg.leadingCoeff]
    have hr_last_component : Q.natDegree < n := by
      rw [← h]
      refine natDegree_lt_natDegree h_log_height_nonneg_2 (degree_sub_lt_left ?_ hP0 h_leading_coeff_eq.symm)
      rw [degree_eq_natDegree hP0, degree_eq_natDegree valuation_subring_integral_2, height_bound_result]
    rw [infimum_related_value]
    calc house_sum_bivariate_poly (Q %ₘ g) ≤ house_sum_bivariate_poly Q * (1 + house_sum_bivariate_poly g) ^ Q.natDegree := ih _ hr_last_component Q rfl
      _ ≤ house_sum_bivariate_poly P * (1 + house_sum_bivariate_poly g) * (1 + house_sum_bivariate_poly g) ^ (n - 1) :=
        mul_le_mul a_mem_q (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (zero_le_one.trans h1) _)
          (mul_nonneg (iterated_house_nonneg P) (zero_le_one.trans h1))
      _ = house_sum_bivariate_poly P * (1 + house_sum_bivariate_poly g) ^ n := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega

private theorem exp_inequality_one_plus_x {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ Real.exp a) : 1 + x ≤
    Real.exp (1 + a) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem g_prime_lower_bound {n d m L Λ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hΛ : 0 ≤ Λ) :
    n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ)) ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
  have hd : 0 ≤ d := hn.trans hnd
  calc n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ))
      ≤ d * d + d * (1 + 2 * m + L + (m + d) * (3 + 6 * d + Λ)) := by gcongr
    _ ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem house_bound_coefficient_house_gauss_norm_bounds {δ m : ℕ} {Λ L : ℝ} (M : auxiliary_data_structure_house_gauss_norm_bounds K δ Λ) (A : (𝓞 K)[X][X])
    (hA : poly_bounded_predicate A m L) (j k : ℕ) :
    Real.log (max 1 (house ((((charpoly_of_mul_matrix M.g A M.monic).coeff j).coeff k : 𝓞 K) : K))) ≤
      (m + δ + 2) ^ 5 * (L + Λ + 1) := by
  classical
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((M.sized.1.2 0).2 0)
  set N := M.g.natDegree with hN
  set H := house_sum_bivariate_poly M.g with h_height_def
  set E := house_sum_bivariate_poly A * (1 + H) ^ (m + N) with hE
  have h_alg_indep_apply : 0 ≤ H := iterated_house_nonneg M.g
  have identity_in_h : 1 ≤ 1 + H := le_add_of_nonneg_right h_alg_indep_apply
  have h_e_eq_zero : 0 ≤ E := mul_nonneg (iterated_house_nonneg A) (pow_nonneg (zero_le_one.trans identity_in_h) _)
  set Mat := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis
      (AdjoinRoot.mk M.g A) with h_mat
  have hentry : ∀ i l, house_sum_bivariate_poly (C (Mat i l)) ≤ E := by
    intro i l
    rw [h_mat, left_mul_matrix_entry_coeff]
    refine (height_of_coeff_le_poly_height _ _).trans ((remainder_height_bound M.monic _).trans ?_)
    have total_coeff_degree : (A * X ^ (l : ℕ)).natDegree ≤ m + N :=
      natDegree_mul_le.trans (add_le_add hA.1 ((natDegree_X_pow_le _).trans l.is_lt.le))
    refine mul_le_mul ?_ (pow_le_pow_right₀ identity_in_h total_coeff_degree) (pow_nonneg (zero_le_one.trans identity_in_h) _)
      (iterated_house_nonneg A)
    calc house_sum_bivariate_poly (A * X ^ (l : ℕ)) ≤ house_sum_bivariate_poly A * 1 :=
          (house_mul_le_mul_height_bound_transcendence _ _).trans (mul_le_mul_of_nonneg_left (house_X_pow_le_one _)
              (iterated_house_nonneg A))
      _ = house_sum_bivariate_poly A := mul_one _
  have hchar : ∀ i l, house_sum_bivariate_poly (Mat.charmatrix i l) ≤ 1 + E := by
    intro i l
    rw [Matrix.charmatrix_apply]
    refine (norm_sub_triangle_height_bound_transcendence _ _).trans (add_le_add ?_ (hentry i l))
    by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : i = l
    · simpa [zero_set_degree_bound_degree_bounds_and_linear_dependence] using house_X_pow_le_one (K := K) 1
    · simp [Matrix.diagonal_apply_ne _ zero_set_degree_bound_degree_bounds_and_linear_dependence, house_zero_eq_zero_height_bound_transcendence_2]
  have det_bound_divisibility : house_sum_bivariate_poly (charpoly_of_mul_matrix M.g A M.monic) ≤ N.factorial * (1 + E) ^ N := by
    rw [charpoly_of_mul_matrix, ← h_mat, Matrix.charpoly, Matrix.det_apply]
    refine (Finset.le_sum_of_subadditive house_sum_bivariate_poly house_zero_eq_zero_height_bound_transcendence_2.le iterated_house_add_le _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' M.monic).dim), (1 + E) ^ N :=
          Finset.sum_le_sum fun σ _ => by
            have H_product_rule : house_sum_bivariate_poly (∏ i, Mat.charmatrix (σ i) i) ≤ (1 + E) ^ N := by
              refine (house_prod_le_prod_height_bound_transcendence _ _).trans ?_
              calc ∏ i, house_sum_bivariate_poly (Mat.charmatrix (σ i) i)
                  ≤ ∏ _i : Fin (AdjoinRoot.powerBasis' M.monic).dim, (1 + E) :=
                    Finset.prod_le_prod₀ (fun i _ => iterated_house_nonneg _) fun i _ => hchar _ _
                _ = (1 + E) ^ N := by simp [hN]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simpa [hs] using H_product_rule
            · simpa [hs, Units.smul_def, gauss_norm_neg_poly] using H_product_rule
      _ = N.factorial * (1 + E) ^ N := by simp [hN, Fintype.card_perm, Fintype.card_fin]
  have hδ : (N : ℝ) ≤ δ := by exact_mod_cast M.degree
  have h_exp_lower : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.exp x := fun x _ => by
    linarith [Real.add_one_le_exp x]
  have height_bound : H ≤ Real.exp (2 + 6 * δ + Λ) := by
    have hs := house_bound_polynomial_total M.sized.1
    push_cast at hs
    have h_poly_ineq : (2 : ℝ) * δ ^ 3 + 1 ≤ Real.exp (1 + 3 * δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have moller_column_decomposition : ((δ : ℝ) + 1) ^ 3 ≤ Real.exp (3 * δ) := by
        rw [show (3 : ℝ) * δ = ((3 : ℕ) : ℝ) * δ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (h_exp_lower _ (by positivity)) 3
      calc (2 : ℝ) * δ ^ 3 + 1 ≤ 2 * (δ + 1) ^ 3 := by
            rw [← sub_nonneg]; ring_nf; positivity
        _ ≤ Real.exp 1 * Real.exp (3 * δ) := mul_le_mul h2 moller_column_decomposition (by positivity) (by positivity)
        _ = Real.exp (1 + 3 * δ) := (Real.exp_add _ _).symm
    calc H ≤ (2 * (δ : ℝ) ^ 3 + 1) ^ 2 * Real.exp Λ := hs
      _ ≤ Real.exp (1 + 3 * δ) ^ 2 * Real.exp Λ := by gcongr
      _ = Real.exp (2 + 6 * δ + Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h_single_le_sum : house_sum_bivariate_poly A ≤ Real.exp (2 * m + L) := by
    calc house_sum_bivariate_poly A ≤ ((m : ℝ) + 1) ^ 2 * Real.exp L := by exact_mod_cast house_bound_polynomial_total hA
      _ ≤ Real.exp m ^ 2 * Real.exp L := by gcongr; exact h_exp_lower _ (by positivity)
      _ = Real.exp (2 * m + L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  set c : ℝ := 3 + 6 * δ + Λ with hc
  set F : ℝ := 1 + 2 * m + L + (m + N) * c with hF
  have h_exp_bound_5 : 1 + H ≤ Real.exp c := by
    rw [hc, show (3 : ℝ) + 6 * δ + Λ = 1 + (2 + 6 * δ + Λ) by ring]
    exact exp_inequality_one_plus_x (by positivity) height_bound
  have h_exp_bound_4 : 1 + E ≤ Real.exp F := by
    rw [hF, show (1 : ℝ) + 2 * m + L + (m + N) * c = 1 + (2 * m + L + (m + N) * c) by ring]
    refine exp_inequality_one_plus_x (by positivity) ?_
    calc E ≤ Real.exp (2 * m + L) * Real.exp c ^ (m + N) :=
          mul_le_mul h_single_le_sum (pow_le_pow_left₀ (zero_le_one.trans identity_in_h) h_exp_bound_5 _)
            (pow_nonneg (zero_le_one.trans identity_in_h) _) (Real.exp_pos _).le
      _ = Real.exp (2 * m + L + (m + N) * c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h_log_factorial_bound : (N.factorial : ℝ) ≤ Real.exp (N * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (by positivity)
          (by linarith [h_exp_lower N (by positivity)]) N
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
  have h_t_prop : (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) := by
    calc (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp (N * N) * Real.exp F ^ N :=
          mul_le_mul h_log_factorial_bound (pow_le_pow_left₀ (by positivity) h_exp_bound_4 N) (by positivity)
              (Real.exp_pos _).le
      _ = Real.exp (N * N + N * F) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) :=
          Real.exp_le_exp.mpr (g_prime_lower_bound (by positivity) hδ (by positivity) hL hΛ)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp (by positivity))
    ((coeff_house_le_iterated_house _ j k).trans (det_bound_divisibility.trans h_t_prop))

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
