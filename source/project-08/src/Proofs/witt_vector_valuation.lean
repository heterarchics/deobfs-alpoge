import Proofs.diophantine_p_adic_properties

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant MvPolynomial

section Height

theorem valuation_nonneg_witt_vector_weight_filtration (a : ℤ) : 0 ≤ negation_vector a := Real.log_nonneg (le_max_left _ _)

theorem valuation_unit_eq_zero {a : ℤ} (h : |(a : ℝ)| ≤ 1) : negation_vector a = 0 := by
  unfold negation_vector
  rw [max_eq_left h, Real.log_one]

theorem valuation_neg_witt_vector_weight_filtration (a : ℤ) : negation_vector (-a) = negation_vector a := by
  unfold negation_vector
  rw [Int.cast_neg, abs_neg]

theorem valuation_add_triangle_witt_vector_weight_filtration (a b : ℤ) : negation_vector (a + b) ≤ negation_vector a + negation_vector b + Real.log 2 := by
  unfold negation_vector
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' : |(a : ℝ)| ≤ max 1 |(a : ℝ)| := le_max_right _ _
  have hb' : |(b : ℝ)| ≤ max 1 |(b : ℝ)| := le_max_right _ _
  have key : max 1 |((a + b : ℤ) : ℝ)| ≤ max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2 := by
    rw [Int.cast_add]
    refine max_le (by nlinarith) ?_
    calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hpa : (0 : ℝ) < max 1 |(a : ℝ)| := lt_of_lt_of_le one_pos ha
  have hpb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_of_lt_of_le one_pos hb
  calc Real.log (max 1 |((a + b : ℤ) : ℝ)|) ≤ Real.log (max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) key
    _ = _ := by
        rw [Real.log_mul (mul_pos hpa hpb).ne' (by norm_num), Real.log_mul hpa.ne' hpb.ne']

theorem valuation_sub_triangle_witt_vector_weight_filtration (a b : ℤ) : negation_vector (a - b) ≤ negation_vector a + negation_vector b + Real.log 2 := by
  rw [sub_eq_add_neg, ← valuation_neg_witt_vector_weight_filtration b]
  exact valuation_add_triangle_witt_vector_weight_filtration a (-b)

theorem valuation_monomial_product_coeff_zero {σ : Type} (i j : σ) (m : σ →₀ ℕ) : negation_vector ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valuation_unit_eq_zero
  rw [coeff_mul_X', coeff_X']
  split_ifs <;> simp

theorem valuation_one_coeff_zero {σ : Type} (m : σ →₀ ℕ) : negation_vector ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valuation_unit_eq_zero
  rw [coeff_one]
  split_ifs <;> simp

theorem valuation_sub_monomial_bound {σ : Type} (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    negation_vector ((F - X i * X j).coeff m) ≤ negation_vector (F.coeff m) + Real.log 2 := by
  rw [coeff_sub]
  have h := valuation_sub_triangle_witt_vector_weight_filtration (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [valuation_monomial_product_coeff_zero] at h
  linarith

theorem valuation_quadratic_bound_witt_vector_weight_filtration {σ : Type} (a b c d : σ) (m : σ →₀ ℕ) :
    negation_vector ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  rw [coeff_sub, MvPolynomial.coeff_add]
  have h1 := valuation_sub_triangle_witt_vector_weight_filtration ((X a * X b : MvPolynomial σ ℤ).coeff m + (X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := valuation_add_triangle_witt_vector_weight_filtration ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d : MvPolynomial σ ℤ).coeff m)
  rw [valuation_monomial_product_coeff_zero, valuation_monomial_product_coeff_zero] at h2
  rw [valuation_one_coeff_zero] at h1
  linarith

theorem monomial_product_total_degree {σ : Type} (i j : σ) : (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Hom
variable {ι φ : Type} {s : ℕ}

theorem hom_expansion_formula (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    hom (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (zero_label : index_type_v1 ι φ s) ^ (E - Finsupp.weight w a) := by
  unfold hom
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]

theorem finsupp_decomp_injective (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl a + Finsupp.single (zero_label : index_type_v1 ι φ s) (E - Finsupp.weight w a) =
      Finsupp.mapDomain Sum.inl b + Finsupp.single (zero_label : index_type_v1 ι φ s) (E - Finsupp.weight w b)) : a = b := by
  ext i
  have := congrArg (fun m => m (Sum.inl i)) h
  simpa [Finsupp.mapDomain_apply, Sum.inl_injective, zero_label, Finsupp.single_apply] using this

theorem hom_coeff_support_in_support_or_zero (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (m : index_type_v1 ι φ s →₀ ℕ) :
    (hom (φ := φ) (s := s) w E U).coeff m = 0 ∨ ∃ a, (hom (φ := φ) (s := s) w E U).coeff m = U.coeff a := by
  classical
  unfold hom
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support,
      Finsupp.mapDomain Sum.inl a + Finsupp.single (zero_label : index_type_v1 ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, ?_⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg]
      intro h
      exact hba (finsupp_decomp_injective w E h)
    · intro h
      exact absurd ha h
  · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
    rw [if_neg]
    intro h
    exact hm ⟨a, ha, h⟩

theorem hom_coeff_abs_value_bound {Q : ℕ} {J : ℝ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hU : ∀ a, (Q : ℝ) * negation_vector (U.coeff a) ≤ J) (m : index_type_v1 ι φ s →₀ ℕ) :
    (Q : ℝ) * negation_vector ((hom (φ := φ) (s := s) w E U).coeff m) ≤ J := by
  rcases hom_coeff_support_in_support_or_zero w E U m with h | ⟨a, h⟩
  · rw [h, valuation_unit_eq_zero (by simp), mul_zero]
    exact left_kernel_of_one_minus_eps
  · rw [h]
    exact hU a

theorem hom_total_degree_bound {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    (hom (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [hom_expansion_formula]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

theorem weight_le_b_times_total_exponent {B : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ B * a.sum (fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

theorem weight_le_weighted_degree_of_support (w : ι → ℕ) (U : MvPolynomial ι ℤ) {a : ι →₀ ℕ} (ha : a ∈ U.support) :
    Finsupp.weight w a ≤ max_poly_weight w U :=
  Finset.le_sup (f := fun a => Finsupp.weight w a) ha

theorem weighted_degree_le_b_times_d {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    max_poly_weight w U ≤ B * d := by
  unfold max_poly_weight
  refine Finset.sup_le fun a ha => (weight_le_b_times_total_exponent w hw a).trans ?_
  exact Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU)

theorem aeval_monomial_scaled_vars {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ) (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem aeval_hom_factorization {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (x : index_type_v1 ι φ s → R)
    (y : ι → R) (hx : ∀ i, x (Sum.inl i) = y i * x zero_label ^ w i) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (hom (φ := φ) (s := s) w E U) = x zero_label ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x zero_label ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [hom_expansion_formula, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_monomial_scaled_vars, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

theorem aeval_int_to_rat_eq_eval_witt_vector_weight_filtration {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on
  · simp
  · simp [*]
  · simp [*]

section parameter_constraints_structure_lattice_approximation_construction

theorem tau_coefficient_quadratic_bound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, τ l ≤ 1 / 4) (l : ι) :
    sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold sum_lo_sq_times
  rw [Nat.ceil_le]
  unfold count_bound_formula
  push_cast
  have h := hτ l
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem polynomial_sum_cubic_bound {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ scaled_k_pow8 k := by
  unfold scaled_k_pow8
  have h1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h3 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
  linarith

theorem scaled_k_pow8_lower_bound_two {k : ℕ} (hk : 1 ≤ k) : 2 ≤ scaled_k_pow8 k := by
  unfold scaled_k_pow8
  have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  linarith

end parameter_constraints_structure_lattice_approximation_construction

section Values

theorem rational_power_identity_witt_vector_weight_filtration (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (frobenius_good_unit_preserved : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (frobenius_good_unit_preserved : ℚ) -
      (frobenius_good_unit_preserved : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm, mul_comm (frobenius_good_unit_preserved : ℚ) ((q : ℚ) ^ b),
    mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

theorem modular_rational_identity_witt_vector_weight_filtration (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (frobenius_good_unit_preserved : ℤ) (hu : frobenius_good_unit_preserved ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % frobenius_good_unit_preserved : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      (((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) - ((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % frobenius_good_unit_preserved) / frobenius_good_unit_preserved : ℤ) : ℚ) /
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
  try ring

end Values

section Main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem main_convergence_bound_instance {n s k diophantine_condition Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (qj_le_mu : (Q' : ℝ) ≤ J) (hQ : Q' ≤ diophantine_condition)
    (hC : hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ) (i : index_type_v2 κ φ s) :
    height_bound_algebraic_independence (scaled_k_pow8 k) Q' (four_times_k k * J) (system_polynomials_witt_vector_weight_filtration n k τ ρ u i) := by
  have h_log_height_nonneg : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have j_squared_eq_neg_one : 0 ≤ J := h_log_height_nonneg.trans qj_le_mu
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_log_nonneg_9 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_three_j_le : 3 * J ≤ (four_times_k k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold four_times_k
    push_cast
    nlinarith
  have log_p_le_bound : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left nonvanishing_log_representation h_log_height_nonneg).trans (by linarith)
  have h_comp_cond : ∀ l, sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2 := tau_coefficient_quadratic_bound n k τ (fun l => (hC.1 l).2)
  have total_coeff_degree := polynomial_sum_cubic_bound hk hnk
  have h2 := scaled_k_pow8_lower_bound_two hk
  have h_deg : ∀ P : MvPolynomial ι ℤ, height_bound_algebraic_independence k diophantine_condition J P → ∀ a, (Q' : ℝ) * negation_vector (P.coeff a) ≤ J := fun P hP a =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (valuation_nonneg_witt_vector_weight_filtration _)).trans (hP.2 a)
  have hhom : ∀ P : MvPolynomial ι ℤ, height_bound_algebraic_independence k diophantine_condition J P →
      (hom (φ := φ) (s := s) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) P) P).totalDegree ≤ scaled_k_pow8 k ∧
      ∀ m, (Q' : ℝ) * negation_vector ((hom (φ := φ) (s := s) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) P) P).coeff m) ≤ J :=
    fun P hP => ⟨(hom_total_degree_bound _ _ _ hP.1).trans ((Nat.add_le_add_left (weighted_degree_le_b_times_d _ h_comp_cond _ hP.1) k).trans total_coeff_degree),
      hom_coeff_abs_value_bound _ _ _ j_squared_eq_neg_one (h_deg P hP)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · show height_bound_algebraic_independence (scaled_k_pow8 k) Q' (four_times_k k * J)
        (hom (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (u j f)) (u j f) - X (nonzero_label j f 0) * X (nonzero_label j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((monomial_product_total_degree _ _).trans h2)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (valuation_sub_monomial_bound
        (hom (φ := φ) (s := s) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (u j f)) (u j f)) (nonzero_label j f 0) (nonzero_label j f 1) m) h_log_height_nonneg
      have h4 := hc m
      nlinarith
    · show height_bound_algebraic_independence (scaled_k_pow8 k) Q' (four_times_k k * J) (X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((monomial_product_total_degree _ _).trans h2) ((monomial_product_total_degree _ _).trans h2))) ?_), fun m => ?_⟩
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · have h1 := mul_le_mul_of_nonneg_left (valuation_quadratic_bound_witt_vector_weight_filtration
          (nonzero_label j f 2 : index_type_v1 ι φ s) zero_label (nonzero_label j f 3) (nonzero_label j f 0) m) h_log_height_nonneg
        nlinarith

theorem aeval_y_ratio_vanishes {n s k diophantine_condition : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (q : ℕ) (hq : q.Prime)
    (hC : hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ) (i : index_type_v2 κ φ s) :
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (system_polynomials_witt_vector_weight_filtration n k τ ρ u i) = 0 := by
  have zero_character_bounded_denominator : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set x : index_type_v1 ι φ s → ℚ := fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x zero_label ^ sum_lo_sq_times n k τ i := by
    intro i
    show (z i : ℚ) / (q : ℚ) ^ (log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ log_scaled_ceil_bound n k q J) ^ sum_lo_sq_times n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show aeval x (hom (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) (ρ i)) = 0
    rw [aeval_hom_factorization _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => weight_le_weighted_degree_of_support _ _ ha), aeval_int_to_rat_eq_eval_witt_vector_weight_filtration,
      (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · have hu := ((hC.2.2 j j.isLt).1 f).2.2.1
    fin_cases a
    · show aeval x (hom (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (u j f)) (u j f) - X (nonzero_label j f 0) * X (nonzero_label j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X,
        aeval_hom_factorization _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => weight_le_weighted_degree_of_support _ _ ha), aeval_int_to_rat_eq_eval_witt_vector_weight_filtration]
      exact rational_power_identity_witt_vector_weight_filtration q (log_scaled_ceil_bound n k q J) (nat_log_eval q z u j f) (max_poly_weight (sum_lo_sq_times n k τ) (u j f)) zero_character_bounded_denominator _
    · show aeval x (X (nonzero_label j f 2) * X zero_label + X (nonzero_label j f 3) * X (nonzero_label j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact modular_rational_identity_witt_vector_weight_filtration q (log_scaled_ceil_bound n k q J) (nat_log_eval q z u j f) zero_character_bounded_denominator _ hu.ne'

theorem y_prime_equals_eval {n k q : ℕ} {J : ℝ} {s : ℕ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {j : ℕ} (hj : j < s)
    (f : φ) : y' (s := s) n k q J z u (conditional_index s j f) = eval z (u j f) := by
  rw [conditional_index, dif_pos hj]
  rfl

end Main

theorem algebraic_independence_property_holds : algebraic_independence_property_witt_vector_weight_filtration := by
  intro ι κ φ _ _ _ n s k _ _ _ hn hnk _ diophantine_condition Q' J z ρ u g τ γ q left_kernel_of_one_minus_eps one_minus_eps_commutes_with_ad hC hq _
  have hk : 1 ≤ k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 := by
    have h1 : Q' + 1 ≤ 10 ^ 4 * k ^ 8 * (Q' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow two_ne_zero _))
  have qj_le_mu : (Q' : ℝ) ≤ J := le_trans (by exact_mod_cast hN) left_kernel_of_one_minus_eps
  exact ⟨fun i => ⟨main_convergence_bound_instance hk hnk qj_le_mu (by omega) hC i, aeval_y_ratio_vanishes q hq hC i⟩,
    fun j hj f => y_prime_equals_eval z u hj f⟩

end bounded_height_framework.E.diophantine_approximation_main_5
