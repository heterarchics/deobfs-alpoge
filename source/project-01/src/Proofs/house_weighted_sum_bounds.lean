import Proofs.integral_trace_approximation

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma house_zero_algebraic_number_theory_minkowski_3 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

private lemma house_one_algebraic_number_theory_minkowski_3 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private def house_weighted_sum (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)

private lemma house_weighted_sum_extend_support (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    house_weighted_sum ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [house_zero_algebraic_number_theory_minkowski_3]

private lemma house_weighted_sum_nonneg (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ house_weighted_sum ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private lemma house_weighted_sum_term_le_sum (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ house_weighted_sum ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [house_zero_algebraic_number_theory_minkowski_3] using house_weighted_sum_nonneg ℓ η

private lemma house_weighted_sum_zero (ℓ : ℝ) : house_weighted_sum ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [house_weighted_sum]

private lemma house_weighted_sum_subadditive (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    house_weighted_sum ℓ (p + q) ≤ house_weighted_sum ℓ p + house_weighted_sum ℓ q := by
  classical
  rw [house_weighted_sum_extend_support ℓ (S := p.support ∪ q.support) support_add,
    house_weighted_sum_extend_support ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    house_weighted_sum_extend_support ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _

private lemma weight_sum_le_sum_weight_algebraic_number_theory_minkowski (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    house_weighted_sum ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house_weighted_sum ℓ (f i) :=
  Finset.le_sum_of_subadditive (house_weighted_sum ℓ) (house_weighted_sum_zero ℓ).le (house_weighted_sum_subadditive ℓ) s f

private lemma weight_monomial_bound (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    house_weighted_sum ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [house_weighted_sum_extend_support ℓ support_monomial_subset]
  simp

private lemma weight_mul_le_mul_weight_algebraic_number_theory_minkowski (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    house_weighted_sum ℓ (p * q) ≤ house_weighted_sum ℓ p * house_weighted_sum ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (weight_sum_le_sum_weight_algebraic_number_theory_minkowski ℓ _ _).trans ?_
  rw [house_weighted_sum, house_weighted_sum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (weight_sum_le_sum_weight_algebraic_number_theory_minkowski ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (weight_monomial_bound ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring

private lemma weight_one_eq_one (ℓ : ℝ) : house_weighted_sum ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, house_weighted_sum_extend_support ℓ support_monomial_subset]
  simp [house_one_algebraic_number_theory_minkowski_3]

private lemma weight_prod_le_prod_weight (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    house_weighted_sum ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, house_weighted_sum ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weight_one_eq_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (weight_mul_le_mul_weight_algebraic_number_theory_minkowski ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (house_weighted_sum_nonneg ℓ _))

private lemma weight_pow_le_pow_weight (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    house_weighted_sum ℓ (p ^ n) ≤ house_weighted_sum ℓ p ^ n := by
  induction n with
  | zero => simp [weight_one_eq_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (weight_mul_le_mul_weight_algebraic_number_theory_minkowski ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (house_weighted_sum_nonneg ℓ _))

private lemma weight_C_le_house (ℓ : ℝ) (a : 𝓞 F) :
    house_weighted_sum ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (weight_monomial_bound ℓ _ _).trans ?_
  simp

private lemma weight_X_le_exp (ℓ : ℝ) (i : Fin r) :
    house_weighted_sum ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (weight_monomial_bound ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [house_one_algebraic_number_theory_minkowski_3]

private lemma support_individual_degree_bound {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)

private lemma support_degree_bound_algebraic_number_theory_minkowski {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => support_individual_degree_bound h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma multivariate_polynomial_support_card_bound {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (support_individual_degree_bound h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp

private lemma k_plus_one_pow_r_le_exp (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r

private lemma two_pow_n_le_exp_n_algebraic_number_theory_minkowski (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma weight_eval_bound {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    house_weighted_sum ℓ (polynomial_evaluation_shift s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have h_linear_map : ∀ i, house_weighted_sum ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := weight_C_le_house (r := r) ℓ (s i)
    have h2 := weight_X_le_exp (F := F) ℓ i
    linarith [house_weighted_sum_subadditive ℓ (C (s i)) (X i), hs i]
  rw [polynomial_evaluation_shift, aeval_def, eval₂_eq']
  refine (weight_sum_le_sum_weight_algebraic_number_theory_minkowski ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (weight_mul_le_mul_weight_algebraic_number_theory_minkowski ℓ _ _).trans ?_
  have hconst : house_weighted_sum ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (weight_C_le_house ℓ _).trans ?_
    simp
  have H_product_rule : house_weighted_sum ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (weight_prod_le_prod_weight ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => house_weighted_sum_nonneg ℓ _)
      (fun i _ => (weight_pow_le_pow_weight ℓ _ _).trans
        (pow_le_pow_left₀ (house_weighted_sum_nonneg ℓ _) (h_linear_map i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst H_product_rule (house_weighted_sum_nonneg ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring

private lemma eval_height_bound_algebraic_number_theory_minkowski {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : bounded_degree_coeff_condition ℓ k P B) : coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m (polynomial_evaluation_shift s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨total_coeff_degree, h_deg⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_deg 0)
  intro ν _
  refine (house_weighted_sum_term_le_sum ℓ _ ν).trans ((weight_eval_bound hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast multivariate_polynomial_support_card_bound total_coeff_degree
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := two_pow_n_le_exp_n_algebraic_number_theory_minkowski (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (h_deg μ) (pow_le_pow_right₀ one_le_two (support_degree_bound_algebraic_number_theory_minkowski total_coeff_degree hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact k_plus_one_pow_r_le_exp k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring

open Finset.HasAntidiagonal in
private lemma height_bound_mul_algebraic_number_theory_minkowski {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : bounded_degree_coeff_condition ℓ k P B) (hP' : bounded_degree_coeff_condition ℓ k' P' B') :
    bounded_degree_coeff_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨total_coeff_degree, h_deg⟩ := hP
  obtain ⟨h_deriv_degree_le, h_bound_52⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_deg 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_bound_52 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (total_coeff_degree i) (h_deriv_degree_le i)), fun ν => ?_⟩
  have log_height_bound_2 : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (h_deg _) (h_bound_52 _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have h_antidiag_card_bound : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (multivariate_polynomial_support_card_bound total_coeff_degree)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum log_height_bound_2
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact k_plus_one_pow_r_le_exp k r

private def indicator_finsupp_algebraic_number_theory_minkowski_3 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private lemma indicator_monomial_degree_eq_ite (J : Finset (Fin r)) (i : Fin r) :
    indicator_finsupp_algebraic_number_theory_minkowski_3 J i = if i ∈ J then 1 else 0 := by
  simp [indicator_finsupp_algebraic_number_theory_minkowski_3]

private lemma indicator_monomial_degree_injective :
    Function.Injective (indicator_finsupp_algebraic_number_theory_minkowski_3 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [indicator_monomial_degree_eq_ite] at this
  split_ifs at this <;> simp_all

private lemma indicator_monomial_degree_eq_card (J : Finset (Fin r)) :
    (indicator_finsupp_algebraic_number_theory_minkowski_3 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [indicator_monomial_degree_eq_ite]

omit [NumberField F] in
private lemma aeval_monomial_indicator (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (indicator_finsupp_algebraic_number_theory_minkowski_3 J) a) = (a : 𝓞 F) * subset_product_x s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [subset_product_x, indicator_monomial_degree_eq_ite, pow_ite, Finset.prod_ite_mem]

private lemma sum_monomial_indicator_coeff_dichotomy (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, indicator_finsupp_algebraic_number_theory_minkowski_3 J = μ ∧
        (∑ J', monomial (indicator_finsupp_algebraic_number_theory_minkowski_3 J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (indicator_finsupp_algebraic_number_theory_minkowski_3 J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, indicator_finsupp_algebraic_number_theory_minkowski_3 J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [indicator_monomial_degree_injective.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show indicator_finsupp_algebraic_number_theory_minkowski_3 J ≠ μ from fun h' => h ⟨J, h'⟩]

omit [NumberField F] in
private lemma exists_polynomial_bounded_eval (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : mv_poly_weight_bounded ℓ c B) : ∃ P, bounded_degree_coeff_condition ℓ 1 P B ∧ aeval s P = pullback_section_to_ring s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (indicator_finsupp_algebraic_number_theory_minkowski_3 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases sum_monomial_indicator_coeff_dichotomy c μ with ⟨J, rfl, -⟩ | h
    · rw [indicator_monomial_degree_eq_ite]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases sum_monomial_indicator_coeff_dichotomy c μ with ⟨J, rfl, h⟩ | h
    · rw [h, indicator_monomial_degree_eq_card]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, pullback_section_to_ring]
    exact Finset.sum_congr rfl fun J _ => aeval_monomial_indicator s J (c J)

theorem polynomial_evaluation_bounds_main_result : polynomial_evaluation_bounds_2 := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => eval_height_bound_algebraic_number_theory_minkowski hs hP, fun P P' hP hP' => height_bound_mul_algebraic_number_theory_minkowski hP hP',
    fun c hc => exists_polynomial_bounded_eval s hc⟩

theorem main_result_two_algebraic_number_theory_minkowski : polynomial_evaluation_bounds_2 := polynomial_evaluation_bounds_main_result

end bounded_height_framework_2.algebraic_number_theory_minkowski
