import Proofs.variable_index_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant MvPolynomial

section Height

private theorem log_bound_for_small_integer {a : ℤ} (h : |(a : ℝ)| ≤ 1) : bounded_height_framework.negation_vector a = 0 := by
  rw [bounded_height_framework.negation_vector, max_eq_left h, Real.log_one]

private theorem height_subadditive_bounds_group (a b : ℤ) : bounded_height_framework.negation_vector (a + b) ≤ bounded_height_framework.negation_vector a + bounded_height_framework.negation_vector b + Real.log 2 := by
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a : ℝ)|
  have hb' := le_max_right 1 |(b : ℝ)|
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

private theorem height_subadditive_sub (a b : ℤ) : bounded_height_framework.negation_vector (a - b) ≤ bounded_height_framework.negation_vector a + bounded_height_framework.negation_vector b + Real.log 2 := by
  have h : bounded_height_framework.negation_vector (-b) = bounded_height_framework.negation_vector b := by rw [bounded_height_framework.negation_vector, bounded_height_framework.negation_vector, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact height_subadditive_bounds_group a (-b)

variable {σ : Type}

private theorem height_coeff_product_two_vars_zero (i j : σ) (m : σ →₀ ℕ) :
    bounded_height_framework.negation_vector ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply log_bound_for_small_integer
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp

private theorem height_coeff_one_zero (m : σ →₀ ℕ) : bounded_height_framework.negation_vector ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply log_bound_for_small_integer
  rw [coeff_one]
  split_ifs <;> simp

private theorem height_coeff_sub_product_bound (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    bounded_height_framework.negation_vector ((F - X i * X j).coeff m) ≤ bounded_height_framework.negation_vector (F.coeff m) + Real.log 2 := by
  have h := height_subadditive_sub (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [height_coeff_product_two_vars_zero, add_zero] at h
  rwa [coeff_sub]

private theorem height_coeff_bilinear_form_bound (a b c d : σ) (m : σ →₀ ℕ) :
    bounded_height_framework.negation_vector ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  have h1 := height_subadditive_sub ((X a * X b + X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := height_subadditive_bounds_group ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d).coeff m)
  rw [height_coeff_product_two_vars_zero, height_coeff_product_two_vars_zero] at h2
  rw [height_coeff_one_zero] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith

private theorem total_degree_product_two_vars (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Homogenize
variable {ι φ : Type} {s : ℕ}

private theorem weighted_eval_expansion (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    homogenize_from_univariate (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X zero_marker ^ (E - Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private theorem weighted_eval_coeff_decomposition (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (m : variable_index_type_bounds_group ι φ s →₀ ℕ) :
    (homogenize_from_univariate w E U).coeff m = 0 ∨ ∃ a, (homogenize_from_univariate w E U).coeff m = U.coeff a := by
  classical
  unfold homogenize_from_univariate
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (zero_marker : variable_index_type_bounds_group ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, zero_marker, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)

private theorem weighted_eval_total_degree_bound {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : (homogenize_from_univariate (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [weighted_eval_expansion]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

private theorem weighted_degree_bound_bounds_group_4 {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : max_weight w U ≤ B * d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

private theorem aeval_monomial_weight_scaling {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ)
    (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
      aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring

private theorem aeval_weighted_eval_identity {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι ℤ) (x : variable_index_type_bounds_group ι φ s → R) (y : ι → R)
    (hx : ∀ i, x (Sum.inl i) = y i * x zero_marker ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (homogenize_from_univariate (φ := φ) (s := s) w E U) = x zero_marker ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x zero_marker ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [weighted_eval_expansion, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_monomial_weight_scaling, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Homogenize

private theorem aeval_int_to_rat_eq_eval_bounds_group {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]

private theorem upper_bound_bounds_group {ι : Type} {n k : ℕ} {τ : ι → ℝ} (hτ : ∀ l, τ l ≤ 1 / 4)
    (l : ι) :
    ceiling_weighted_value n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [ceiling_weighted_value, Nat.ceil_le, scaling_factor_bounds_group]
  push_cast
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [hτ l]

section Values

private theorem rational_power_identity_bounds_group (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (frobenius_good_unit_preserved : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (frobenius_good_unit_preserved : ℚ) -
      (frobenius_good_unit_preserved : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (frobenius_good_unit_preserved : ℚ) ((q : ℚ) ^ b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

private theorem modular_rational_identity_bounds_group (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (frobenius_good_unit_preserved : ℤ) (hu : frobenius_good_unit_preserved ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % frobenius_good_unit_preserved : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) *
        (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1) - (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) % frobenius_good_unit_preserved) / frobenius_good_unit_preserved : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((frobenius_good_unit_preserved : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have h_a_le_bound : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / frobenius_good_unit_preserved = B
  push_cast
  rw [h_a_le_bound]
  field_simp
  ring

end Values

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem main_scaling_condition_conclusion {diophantine_condition Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (qj_le_mu : (Q' : ℝ) ≤ J) (hQ : Q' ≤ diophantine_condition)
    (hC : bounded_height_framework.hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ) (i : auxiliary_index_type_bounds_group κ φ s) :
    bounded_height_framework.height_bound_algebraic_independence (large_threshold_bounds_group k) Q' (linear_factor_bounds_group k * J) (polynomial_relation_generator n k τ ρ u i) := by
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_three_j_le : 3 * J ≤ (linear_factor_bounds_group k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [linear_factor_bounds_group]
    push_cast
    nlinarith
  have log_p_le_bound : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left nonvanishing_log_representation h_log_height_nonneg_2).trans (by linarith)
  have z_sub_x_ne_zero : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have total_coeff_degree : k + (n + 1) * k ^ 2 * k ≤ large_threshold_bounds_group k := by
    have : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
      calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
        _ = 2 * k ^ 4 := by ring
    rw [large_threshold_bounds_group]
    omega
  have h2 : 2 ≤ large_threshold_bounds_group k := by
    rw [large_threshold_bounds_group]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom : ∀ P : MvPolynomial ι ℤ, bounded_height_framework.height_bound_algebraic_independence k diophantine_condition J P →
      bounded_height_framework.height_bound_algebraic_independence (large_threshold_bounds_group k) Q' J (homogenize_from_univariate (φ := φ) (s := s) (ceiling_weighted_value n k τ)
        (max_weight (ceiling_weighted_value n k τ) P) P) := fun P hP =>
    ⟨(weighted_eval_total_degree_bound _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (weighted_degree_bound_bounds_group_4 _ (upper_bound_bounds_group fun l => (hC.1 l).2) _ hP.1) k).trans total_coeff_degree,
      fun m => by
        rcases weighted_eval_coeff_decomposition (ceiling_weighted_value n k τ) (max_weight (ceiling_weighted_value n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, log_bound_for_small_integer (by simp), mul_zero]
          exact h_log_height_nonneg_2.trans qj_le_mu
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change bounded_height_framework.height_bound_algebraic_independence _ _ _ (homogenize_from_univariate _ _ (u j f) - X (variable_entry j f 0) * X (variable_entry
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((total_degree_product_two_vars _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (height_coeff_sub_product_bound (homogenize_from_univariate (φ := φ) (s := s)
        (ceiling_weighted_value n k τ) (max_weight (ceiling_weighted_value n k τ) (u j f)) (u j f))
        (variable_entry j f 0) (variable_entry j f 1) m) h_log_height_nonneg_2
      have := hc m
      nlinarith
    · change bounded_height_framework.height_bound_algebraic_independence _ _ _ (X (variable_entry j f 2) * X zero_marker +
        X (variable_entry j f 3) * X (variable_entry j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((total_degree_product_two_vars _ _).trans h2) ((total_degree_product_two_vars _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (height_coeff_bilinear_form_bound
        (variable_entry j f 2 : variable_index_type_bounds_group ι φ s) zero_marker (variable_entry j f 3) (variable_entry j f 0) m)
        h_log_height_nonneg_2
      nlinarith

omit [Fintype ι] [Fintype κ] in
private theorem aeval_construction_vanishes {diophantine_condition : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {q : ℕ} (hq : q ≠ 0) (hC : bounded_height_framework.hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ)
    (i : auxiliary_index_type_bounds_group κ φ s) :
    aeval (fun l => (integer_encoding_map n k q J z u l : ℚ) / (q : ℚ) ^ natural_degree_map n k q J τ z u l)
      (polynomial_relation_generator n k τ ρ u i) = 0 := by
  have zero_character_bounded_denominator : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x : variable_index_type_bounds_group ι φ s → ℚ :=
    fun l => (integer_encoding_map n k q J z u l : ℚ) / (q : ℚ) ^ natural_degree_map n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x zero_marker ^ ceiling_weighted_value n k τ i := fun i => by
    change (z i : ℚ) / (q : ℚ) ^ (logarithmic_threshold_count n k q J * ceiling_weighted_value n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ logarithmic_threshold_count n k q J) ^ ceiling_weighted_value n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => aeval_weighted_eval_identity (φ := φ) (s := s) (ceiling_weighted_value n k τ)
    (max_weight (ceiling_weighted_value n k τ) U) U x (fun i => (z i : ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (homogenize_from_univariate _ _ (ρ i)) = 0
    rw [hU, aeval_int_to_rat_eq_eval_bounds_group, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (homogenize_from_univariate _ _ (u j f) - X (variable_entry j f 0) * X (variable_entry j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, aeval_int_to_rat_eq_eval_bounds_group]
      exact rational_power_identity_bounds_group q _ _ _ zero_character_bounded_denominator _
    · change aeval x (X (variable_entry j f 2) * X zero_marker +
        X (variable_entry j f 3) * X (variable_entry j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact modular_rational_identity_bounds_group q _ _ zero_character_bounded_denominator _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'

theorem main_combined_result_bounds_group (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {diophantine_condition Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (left_kernel_of_one_minus_eps : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ diophantine_condition) (hC : bounded_height_framework.hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ) (hq : q.Prime)
    (h_extra_14 : (q : ℝ) ≤ 2 * (linear_factor_bounds_group k * J) ^ 10) (i : auxiliary_index_type_bounds_group κ φ s) :
    bounded_height_framework.height_bound_algebraic_independence (large_threshold_bounds_group k) Q' (linear_factor_bounds_group k * J) (polynomial_relation_generator n k τ ρ u i) ∧
      aeval (fun l => (integer_encoding_map n k q J z u l : ℚ) / (q : ℚ) ^ natural_degree_map n k q J τ z u l)
        (polynomial_relation_generator n k τ ρ u i) = 0 := by
  have hk : 0 < k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨main_scaling_condition_conclusion hk hnk (le_trans (by exact_mod_cast hN) left_kernel_of_one_minus_eps) (by omega) hC i,
    aeval_construction_vanishes hq.ne_zero hC i⟩

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem eval_indexed_polynomial_equals_evaluation {q : ℕ} {J : ℝ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {j : ℕ} (hj : j < s) (f : φ) :
    integer_encoding_map n k q J z u (conditional_variable_embedding s j f) = eval z (u j f) := by
  simp only [conditional_variable_embedding, hj, ↓reduceDIte]
  rfl

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
