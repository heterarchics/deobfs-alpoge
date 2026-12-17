import Proofs.integral_trace_approximation
import Proofs.poly_congruence_coefficients

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial Finset gauss_norm_congruence_coefficients

section def_covering_with_mass_bound

private lemma substitution_at_zero_variable {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    coordinate_change_map i₁ a h i₁ = X i₁ := by
  simp [coordinate_change_map, ha, hh]

private lemma constant_coeff_of_lifted_poly {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (polynomial_evaluation_shift s P) = aeval s P := by
  unfold polynomial_evaluation_shift
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

private lemma product_powers_as_monomial {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma binomial_expansion_C_plus_X {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

private lemma truncated_lemma_coefficient {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
    let b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i)
    b i₁ = 0 ∧ (∀ j, j ≠ i₁ → b j = μ j) ∧ μ = Finsupp.single i₁ (μ i₁) + b := by
  classical
  intro b
  have hb : ∀ j, b j = if j = i₁ then 0 else μ j := by
    intro j
    simp only [b, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [sum_ite_eq']
    by_cases hj : j = i₁ <;> simp [hj]
  refine ⟨by rw [hb, ite_eq_left rfl], fun j hj => by rw [hb, ite_eq_right hj], ?_⟩
  ext j
  rw [Finsupp.add_apply, hb, Finsupp.single_apply]
  by_cases hj : j = i₁
  · subst hj; simp
  · simp [hj, Ne.symm hj]

private lemma coefficient_of_C_plus_X_power {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (kernel_nonzero : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ lex_order_weak i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := truncated_lemma_coefficient i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with b_def_3
  set a := μ i₁ with ha_def
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [product_powers_as_monomial, ← b_def_3, binomial_expansion_C_plus_X, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have group_convolution_form : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
  refine ⟨fun hνμ => ?_, fun hνμ hE => ?_⟩
  · rw [hcoeff, hνμ, ite_eq_left (by rw [hμ]; exact le_add_self)]
    have hsub : μ - b = Finsupp.single i₁ a := by
      conv_lhs => rw [hμ]
      rw [add_tsub_cancel_right]
    rw [hsub, sum_eq_single a]
    · simp
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Finsupp.single_injective i₁ h), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self a)) h
  · rw [hcoeff]
    split_ifs with tsub_add_cancel_of_le_2
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le tsub_add_cancel_of_le_2]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [kernel_nonzero]
        have eval_rename_sum_inr_eq_aeval_map : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have bounded_rational_projection_from_linear_map : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl

end def_covering_with_mass_bound

section Bounds

private lemma mem_degree_interval_iff {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ finsupp_bounded_degree_finite_set r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [finsupp_bounded_degree_finite_set, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩

private lemma lex_order_weak_irreflexive_same_index {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ lex_order_weak i₁ i₂ μ μ := by
  unfold lex_order_weak lex_order_strict; omega

private lemma lex_order_weak_fails_at_zero_degree {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ lex_order_strict i₁ i₂ 0 μ := by
  unfold lex_order_strict; simp

private lemma relation_zero_degree_eq_degree {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : lex_order_weak i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold lex_order_weak lex_order_strict at h; simp at h; omega

private lemma exp_product_bound {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_m_le_n : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right h_m_le_n (Real.exp_pos _).le
  have imaginary_part_inequality : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
    have h1 : 1 ≤ Real.exp (r * m + β) := Real.one_le_exp (by positivity)
    rw [Real.exp_add (r * m + β) 1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (Real.exp_pos (r * m + β)).le]
  have hY : 4 * Real.exp (ℓ + A) ≤ Real.exp (ℓ + A + 2) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le]
    calc 4 * Real.exp (ℓ + A) ≤ Real.exp 2 * Real.exp (ℓ + A) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (ℓ + A + 2) := by rw [← Real.exp_add]; ring_nf
  have eval_option_bound : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul imaginary_part_inequality eval_option_bound (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have term_xpqcrm : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have cubic_diophantine_bound_for_helper_fn : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha term_xpqcrm (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine cubic_diophantine_bound_for_helper_fn.trans (Real.exp_le_exp.2 ?_)
  have exponential_inverse_for_level_two : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have h_key_result := mul_le_mul_of_nonneg_left hA exponential_inverse_for_level_two
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have eval_rename_sum_inr_eq_aeval_map : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have bounded_rational_projection_from_linear_map : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have bounded_height_and_index_main_implication : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have nonzero_weight_existence_main_implication_chains_2 : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith

private lemma product_polynomial_height_bound {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (kernel_nonzero : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : house_degree_weighted_sum ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : house_degree_weighted_sum ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → house_degree_weighted_sum ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    house_degree_weighted_sum ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, house_degree_weighted_sum ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases norm_inv_two_i_complex_le_one : i = i₂
      · subst norm_inv_two_i_complex_le_one; simpa [hw, hi1] using h2
      · simpa [hw, hi1, norm_inv_two_i_complex_le_one] using h3 i norm_inv_two_i_complex_le_one
  have existence_special_eigenvector : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, kernel_nonzero]; ring
    · by_cases norm_inv_two_i_complex_le_one : i = i₂
      · subst norm_inv_two_i_complex_le_one; simp [hw, hi1]; ring
      · simp [hw, hi1, norm_inv_two_i_complex_le_one]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => existence_special_eigenvector i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc house_degree_weighted_sum ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, house_degree_weighted_sum ℓ (Γ i ^ μ i) := gauss_norm_finset_prod _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => house_nonneg_house_function_norm_inequality _ _) fun i _ =>
          (gauss_norm_pow _ _ _).trans (pow_le_pow_left₀ (house_nonneg_house_function_norm_inequality _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]

private lemma house_bound_interpolation_product {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (beta_le_a : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    house_degree_weighted_sum ℓ (N.truncation_submodule i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have h_sum_eq_3 : N.truncation_submodule i = y i + aeval y (map ι (N.h i)) := by
    simp only [auxiliary_data_structure_algebraic_number_theory_minkowski.truncation_submodule, coordinate_change_map, map_commutes_with_aeval_gauss_norm_congruence_coefficients, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with h_y_def_4
  have h_r_bound_le_qy : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [h_y_def_4]; linarith
  have hX : ∀ j, house_degree_weighted_sum ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := house_monomial_le (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := house_one_le_one_gauss_norm_congruence_coefficients (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact house_bounded_by_infinite_places_gauss_norm_congruence_coefficients _ fun w => (N.place_bound_exp_a w).2
    · have := N.a_prime_bound j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 beta_le_a
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have h_rxj_in_o : ∀ j, house_degree_weighted_sum ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (house_sub_le _ _ _).trans ?_
    have h1 := (house_weight_mul_le_mul ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((gauss_norm_constant_bound _ _).trans (ha j)) (hX i₁) (house_nonneg_house_function_norm_inequality _ _) (by positivity))
    have h2 := hX j
    have exp_nilpotent_intertiner : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [h_y_def_4, exp_nilpotent_intertiner]
    nlinarith [Real.exp_pos ℓ]
  have hh : house_degree_weighted_sum ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine aeval_weight_bound ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) h_rxj_in_o h_r_bound_le_qy
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.truncation_degree_bound i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [h_sum_eq_3]
  refine (gauss_norm_triangle_ineq _ _ _).trans ?_
  have eval_option_bound : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ h_r_bound_le_qy hm
  have := h_rxj_in_o i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]

end Bounds

private lemma constant_coeff_aeval_zero_algebraic_number_theory_minkowski {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp

theorem main_result_first_proof_algebraic_number_theory_minkowski_3 : prop_implication_h_algebraic_number_theory_minkowski := by
  intro hSR h_one_le_mul F _ _ r m s i₁ i₂ ℓ β A N Φ γ kernel_nonzero hℓ hβ hA hinv h_diag_bound hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := coordinate_change_map i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with diagonalize_cover_result
  have h_inv_pair : inverse_pair_mod_low_degree m Φ' G' := rel_iso_tuple_preserved_under_ring_map ι hinv
  have phi_zero : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (h_inv_pair.1 i).1
  have h_min_spec : ∀ i, constantCoeff (G' i) = 0 := fun i => (h_inv_pair.1 i).2
  have h_injective : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (mem_degree_interval_iff μ).1 hμ
  have exponential_inverse_for_level_two : 2 ≤ m := by omega
  have h_poly_coeff_nonneg : 0 ≤ A := by nlinarith
  have beta_le_a : β ≤ A := by nlinarith
  obtain ⟨Γ, h_mem_4, h_gamma_exists, power_lower_bound, h_congruence_subgroup⟩ := hSR F r m s i₁ i₂ ℓ β A N kernel_nonzero hℓ hβ hA
  have lex_order_neg : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ lex_order_strict i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => h_one_le_mul F r m i₁ i₂ Φ' G' Γ kernel_nonzero h_inv_pair h_mem_4 μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → mv_poly_agree_up_to_degree m (polynomial_evaluation_shift s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose pair_type_of_A_F h_t using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, substitution_at_zero_variable i₁ N.a N.h N.first.1 N.first.2, map_X]
  have h_truncation_agreement : ∀ i, mv_poly_agree_up_to_degree m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (h_inv_pair.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, pair_type_of_A_F i ^ μ i with hQ
  set box_theta_transform := aeval Φ' (map ι (polynomial_evaluation_shift s Q)) with mat_vec_eq_delta
  have h_pure_transform_zero : pure → box_theta_transform = 0 := by
    intro h; simp [box_theta_transform, Q, h, polynomial_evaluation_shift]
  have h_not_pure : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → box_theta_transform.coeff ν = 1) ∧ (ν ≠ μ → ¬ lex_order_weak i₁ i₂ ν μ → box_theta_transform.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have theta_transform_eq : box_theta_transform = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (pair_type_of_A_F i) ^ μ i := by
      rw [mat_vec_eq_delta, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, pair_type_of_A_F i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have trunc_agreement_2 : mv_poly_agree_up_to_degree m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact congruent_mod_add (congruent_mod_refl_gauss_norm_congruence_coefficients m _) (h_truncation_agreement i₁)
    have h_trunc_agree : ∀ i ∈ univ.erase i₁, mv_poly_agree_up_to_degree m (Ψ (pair_type_of_A_F i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine congruent_mod_pow_gauss_norm_congruence_coefficients (congruent_mod_trans ?_ (h_truncation_agreement i)) _
      exact congruent_mod_aeval_cong phi_zero (rel_iso_preserved_under_ring_map ι (h_t i hi'))
    have left_kernel_of_one_minus_eps : mv_poly_agree_up_to_degree m box_theta_transform ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [theta_transform_eq]; exact congruent_mod_mul_gauss_norm_congruence_coefficients (congruent_mod_pow_gauss_norm_congruence_coefficients trunc_agreement_2 _) (congruent_mod_finset_prod _ h_trunc_agree)
    obtain ⟨h1, h2⟩ := coefficient_of_C_plus_X_power i₁ i₂ kernel_nonzero (ι (s i₁)) μ ν
    exact ⟨fun e => (left_kernel_of_one_minus_eps ν hν).trans (h1 e), fun e hE => (left_kernel_of_one_minus_eps ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set power_of_two_bound_approximation_framework := aeval Φ' W with s_comp_c_eq
  have lex_order_neg_2 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ lex_order_strict i₁ i₂ ν μ →
      power_of_two_bound_approximation_framework.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [s_comp_c_eq, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, lex_order_neg ν hν hD]
    split_ifs <;> simp
  choose int_vec_to_real_vec_bounded_lattice_approximation hzr using fun ν : Fin r →₀ ℕ =>
    house_approximation_existence γ h_diag_bound (power_of_two_bound_approximation_framework.coeff ν - (M : F) * box_theta_transform.coeff ν)
  set S := (finsupp_bounded_degree_finite_set r m).filter fun ν => lex_order_weak i₁ i₂ ν μ with hS
  have h_not_in_set : μ ∉ S := fun h => lex_order_weak_irreflexive_same_index i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (int_vec_to_real_vec_bounded_lattice_approximation ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have h_witness_2 : ∀ ν ∈ S, z.coeff ν = int_vec_to_real_vec_bounded_lattice_approximation ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => h_not_in_set (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have h_coeff : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, h_not_in_set]
  have h_cross_block : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (polynomial_evaluation_shift s P) with hT
  have h_t_decompose : T = C (M : F) * map ι (polynomial_evaluation_shift s Q) + map ι (polynomial_evaluation_shift s P') := by
    simp [T, P, polynomial_evaluation_shift]
  have hypothesis_name : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * box_theta_transform.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : mv_poly_agree_up_to_degree m (map ι (polynomial_evaluation_shift s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := rel_iso_preserved_under_ring_map ι hP'
      rwa [map_mul, map_C, map_commutes_with_aeval_gauss_norm_congruence_coefficients] at this
    have h2 : mv_poly_agree_up_to_degree m (aeval Φ' (map ι (polynomial_evaluation_shift s P'))) (C (ι γ) * map ι z) := by
      refine congruent_mod_trans (congruent_mod_aeval_cong phi_zero h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact congruent_mod_mul_gauss_norm_congruence_coefficients (congruent_mod_refl_gauss_norm_congruence_coefficients m _) (h_inv_pair.2 _).1
    intro ν hν
    rw [h_t_decompose, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (int_vec_to_real_vec_bounded_lattice_approximation ν) + (M : F) * box_theta_transform.coeff ν - power_of_two_bound_approximation_framework.coeff ν := ⟨_, rfl⟩
  have dominating_seq_bound : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((power_of_two_bound_approximation_framework.coeff ν - (M : F) * box_theta_transform.coeff ν) - (γ : F) * (int_vec_to_real_vec_bounded_lattice_approximation ν : F)) := by
      rw [he]; ring
    rw [h, house_neg_house_function_norm_inequality]; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have h_special_derivation : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have lex_order_not_in_s : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ lex_order_strict i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact lex_order_weak_fails_at_zero_degree i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(mem_degree_interval_iff κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have h_not_pure_2 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ lex_order_weak i₁ i₂ κ μ := by
    intro κ hκ hS' hp h_k_exists
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at h_k_exists; exact hp (relation_zero_degree_eq_degree h_k_exists)
    · exact hS' (mem_filter.2 ⟨(mem_degree_interval_iff κ).2 ⟨by omega, hκ⟩, h_k_exists⟩)
  have coeff_zero_outside : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → box_theta_transform.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [h_pure_transform_zero hp, coeff_zero_mvp]
    · exact (h_not_pure hp κ hκ).2 hne' (h_not_pure_2 κ hκ hS' hp)
  have hJ2 : mv_poly_agree_up_to_degree m (aeval Φ' T) (power_of_two_bound_approximation_framework + E) := by
    intro κ hκ
    rw [hypothesis_name κ hκ, coeff_add', h_special_derivation]
    by_cases h_kappa_le_s : κ ∈ S
    · rw [ite_eq_left h_kappa_le_s, h_witness_2 κ h_kappa_le_s, he]; ring
    · rw [ite_eq_right h_kappa_le_s, add_zero, lex_order_neg_2 κ hκ (lex_order_not_in_s κ hκ h_kappa_le_s)]
      by_cases kappa_eq_mu : κ = μ
      · rw [ite_eq_left kappa_eq_mu, kappa_eq_mu, h_coeff]
        by_cases hp : pure
        · rw [h_pure_transform_zero hp, coeff_zero_mvp]; simp [lead, hp]; ring
        · rw [(h_not_pure hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right kappa_eq_mu, coeff_zero_outside κ hκ h_kappa_le_s kappa_eq_mu, h_cross_block κ h_kappa_le_s kappa_eq_mu]; simp
  have h_kernel_bound_2 : mv_poly_agree_up_to_degree m T (W + aeval G' E) := by
    have h1 : mv_poly_agree_up_to_degree m T (aeval G' (aeval Φ' T)) := congruent_mod_symm (h_inv_pair.2 T).2
    have h2 : mv_poly_agree_up_to_degree m (aeval G' (aeval Φ' T)) (aeval G' (power_of_two_bound_approximation_framework + E)) := congruent_mod_aeval_cong h_min_spec hJ2
    have h3 : mv_poly_agree_up_to_degree m (aeval G' (power_of_two_bound_approximation_framework + E)) (W + aeval G' E) := by
      rw [map_add]; exact congruent_mod_add (h_inv_pair.2 W).2 (congruent_mod_refl_gauss_norm_congruence_coefficients m _)
    exact congruent_mod_trans h1 (congruent_mod_trans h2 h3)
  have h_coeff_eq_3 : ∀ ν, ι ((aeval Φ (polynomial_evaluation_shift s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, map_commutes_with_aeval_gauss_norm_congruence_coefficients]
  have zero_degree_lt_m : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have zero_in_s : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (mem_degree_interval_iff _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have h_zero_ne_mu : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [kernel_eval_map, RingHom.mem_ker]
    apply h_injective
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← constant_coeff_of_lifted_poly, ← constantCoeff_map, ← hT, ← constant_coeff_aeval_zero_algebraic_number_theory_minkowski phi_zero,
        constantCoeff_eq]
    rw [h, hypothesis_name 0 zero_degree_lt_m, coeff_zero_outside 0 zero_degree_lt_m zero_in_s h_zero_ne_mu, h_cross_block 0 zero_in_s h_zero_ne_mu]
    simp
  ·
    apply h_injective
    rw [h_coeff_eq_3, hypothesis_name μ hμm, h_coeff]
    by_cases hp : pure
    · rw [h_pure_transform_zero hp, coeff_zero_mvp, ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(h_not_pure hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' h_k_exists
    have h_nu_not_mem : ν ∉ S := fun h => h_k_exists (mem_filter.1 h).2
    have h_inv_power_in_submod := ((mem_degree_interval_iff ν).1 hν).2
    apply h_injective
    rw [h_coeff_eq_3, hypothesis_name ν h_inv_power_in_submod, coeff_zero_outside ν h_inv_power_in_submod h_nu_not_mem hne', h_cross_block ν h_nu_not_mem hne']
    simp
  ·
    intro κ hκ
    have hc : (((polynomial_evaluation_shift s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← h_kernel_bound_2 κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have intro_hypothesis_4 : house_degree_weighted_sum ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (aeval_weight_bound ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => house_bound_interpolation_product N ℓ hℓ h_poly_coeff_nonneg beta_le_a (by omega) i) hK1).trans
        (exp_product_bound exponential_inverse_for_level_two hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [h_special_derivation] at hν'
        split_ifs at hν' with h_nu_not_mem
        · exact ((mem_degree_interval_iff ν).1 (mem_filter.1 h_nu_not_mem).1).2
        · exact absurd rfl hν'
      · rw [h_special_derivation]; split_ifs
        · exact dominating_seq_bound ν
        · rw [house_zero_house_function_norm_inequality]; exact (Real.exp_pos β).le
    have h_val_bound_2 : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (house_int_le_abs_gauss_norm_congruence_coefficients M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact house_one_le_one_gauss_norm_congruence_coefficients
    have h_param_4 := product_polynomial_height_bound ℓ A kernel_nonzero μ Γ h_gamma_exists power_lower_bound h_congruence_subgroup
    have z_sub_x_ne_zero : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have house_degree_bound : house_degree_weighted_sum ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (house_weight_mul_le_mul _ _ _).trans ?_
      have l_pos : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc house_degree_weighted_sum ℓ (C (ι ((M : 𝓞 F) * lead))) * house_degree_weighted_sum ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((gauss_norm_constant_bound _ _).trans h_val_bound_2) (h_param_4.trans ?_)
              (house_nonneg_house_function_norm_inequality _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right z_sub_x_ne_zero (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ house_degree_weighted_sum ℓ W + house_degree_weighted_sum ℓ (aeval G' E) :=
          add_le_add (house_term_le_sum _ _ _) (house_term_le_sum _ _ _)
      _ ≤ _ := add_le_add house_degree_bound intro_hypothesis_4

theorem main_result_second_proof_algebraic_number_theory_minkowski_3 : prop_implication_h_algebraic_number_theory_minkowski := main_result_first_proof_algebraic_number_theory_minkowski_3

end bounded_height_framework.algebraic_number_theory_minkowski
