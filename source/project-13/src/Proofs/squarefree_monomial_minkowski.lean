import Proofs.integral_trace_approximation
import Proofs.minkowski_lattice_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ}

private def indicator_finsupp_algebraic_number_theory_minkowski_2 (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

private def squarefree_monomial (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (indicator_finsupp_algebraic_number_theory_minkowski_2 J) 1

private def linear_combination_monomials_algebraic_number_theory_minkowski : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ squarefree_monomial

private theorem monomial_mem_indicator (J : Finset (Fin r)) (i : Fin r) :
    indicator_finsupp_algebraic_number_theory_minkowski_2 J i = if i ∈ J then 1 else 0 := by
  simp [indicator_finsupp_algebraic_number_theory_minkowski_2, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem monomial_injective_2 : Function.Injective (indicator_finsupp_algebraic_number_theory_minkowski_2 (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [monomial_mem_indicator] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all

private theorem monomial_degree_eq_card (J : Finset (Fin r)) : (indicator_finsupp_algebraic_number_theory_minkowski_2 J).degree = J.card := by
  simp [indicator_finsupp_algebraic_number_theory_minkowski_2, map_sum, Finsupp.degree_single]

private theorem singleton_monomial_eq_X (i : Fin r) : squarefree_monomial {i} = X i := by
  simp [squarefree_monomial, indicator_finsupp_algebraic_number_theory_minkowski_2, X]

private theorem aeval_monomial_eq_prod_algebraic_number_theory_minkowski (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (squarefree_monomial J) = ∏ i ∈ J, s i := by
  rw [squarefree_monomial, indicator_finsupp_algebraic_number_theory_minkowski_2, monomial_sum_one, map_prod]
  simp [aeval_monomial]

private theorem aeval_linear_combination_eq_sum (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (linear_combination_monomials_algebraic_number_theory_minkowski c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [linear_combination_monomials_algebraic_number_theory_minkowski, Fintype.linearCombination_apply, map_sum, aeval_monomial_eq_prod_algebraic_number_theory_minkowski]

private theorem eq_sum_products (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    tensor_table_evaluate s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [tensor_table_evaluate, subset_product_x, zsmul_eq_mul]

private theorem sum_monomial_indicator_coeff_dichotomy (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (linear_combination_monomials_algebraic_number_theory_minkowski c).coeff (indicator_finsupp_algebraic_number_theory_minkowski_2 J) = c J := by
  rw [linear_combination_monomials_algebraic_number_theory_minkowski, Fintype.linearCombination_apply, coeff_sum]
  simp only [squarefree_monomial, coeff_smul, coeff_monomial, smul_eq_mul, monomial_injective_2.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp

private theorem coeff_zero_outside_support_algebraic_number_theory_minkowski (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, indicator_finsupp_algebraic_number_theory_minkowski_2 J ≠ μ) : (linear_combination_monomials_algebraic_number_theory_minkowski c).coeff μ = 0 := by
  rw [linear_combination_monomials_algebraic_number_theory_minkowski, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [squarefree_monomial, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]

private theorem coeff_degree_bound_algebraic_number_theory_minkowski {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : mv_poly_weight_bounded ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((linear_combination_monomials_algebraic_number_theory_minkowski c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, indicator_finsupp_algebraic_number_theory_minkowski_2 J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [sum_monomial_indicator_coeff_dichotomy, monomial_degree_eq_card]
    exact hc J
  · push Not at h
    simp [coeff_zero_outside_support_algebraic_number_theory_minkowski c μ h, hB]

private def relation_polynomial_algebraic_number_theory_minkowski (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  squarefree_monomial p.1 * squarefree_monomial p.2 - linear_combination_monomials_algebraic_number_theory_minkowski (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))

private theorem scalar_mul_in_span_algebraic_number_theory_minkowski (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • relation_polynomial_algebraic_number_theory_minkowski s σ p ∈ Ideal.span (Set.range (relation_polynomial_algebraic_number_theory_minkowski s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))

private theorem relation_in_kernel [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (linear_combination_monomials_algebraic_number_theory_minkowski (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    relation_polynomial_algebraic_number_theory_minkowski s σ p ∈ kernel_eval_map s := by
  rw [kernel_eval_map, RingHom.mem_ker]
  simp [relation_polynomial_algebraic_number_theory_minkowski, hσ, aeval_monomial_eq_prod_algebraic_number_theory_minkowski]

private theorem exists_reduction_mod_relation_ideal (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - linear_combination_monomials_algebraic_number_theory_minkowski c ∈ Ideal.span (Set.range (relation_polynomial_algebraic_number_theory_minkowski s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : linear_combination_monomials_algebraic_number_theory_minkowski (r := r) (Pi.single ∅ a) = C a := by
      simp [linear_combination_monomials_algebraic_number_theory_minkowski, Fintype.linearCombination_apply_single, squarefree_monomial, indicator_finsupp_algebraic_number_theory_minkowski_2,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : linear_combination_monomials_algebraic_number_theory_minkowski c * X i -
        linear_combination_monomials_algebraic_number_theory_minkowski (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • relation_polynomial_algebraic_number_theory_minkowski s σ (J, {i}) := by
      simp only [relation_polynomial_algebraic_number_theory_minkowski, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← singleton_monomial_eq_X, linear_combination_monomials_algebraic_number_theory_minkowski, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - linear_combination_monomials_algebraic_number_theory_minkowski (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - linear_combination_monomials_algebraic_number_theory_minkowski c) * X i + ∑ J, c J • relation_polynomial_algebraic_number_theory_minkowski s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => scalar_mul_in_span_algebraic_number_theory_minkowski s σ _ _)

private theorem kernel_element_in_relation_ideal (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (linear_combination_monomials_algebraic_number_theory_minkowski c) = 0) :
    linear_combination_monomials_algebraic_number_theory_minkowski c ∈ Ideal.span (Set.range (relation_polynomial_algebraic_number_theory_minkowski s σ)) := by
  have key : linear_combination_monomials_algebraic_number_theory_minkowski c = ∑ J, c J • relation_polynomial_algebraic_number_theory_minkowski s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aeval_linear_combination_eq_sum, hc, map_zero]
    have h1 : ∑ J, c J • linear_combination_monomials_algebraic_number_theory_minkowski (σ (∏ i ∈ J, s i)) =
        linear_combination_monomials_algebraic_number_theory_minkowski (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : squarefree_monomial (r := r) ∅ = 1 := by simp [squarefree_monomial, indicator_finsupp_algebraic_number_theory_minkowski_2]
    simp only [relation_polynomial_algebraic_number_theory_minkowski, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, linear_combination_monomials_algebraic_number_theory_minkowski, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => scalar_mul_in_span_algebraic_number_theory_minkowski s σ _ _

private theorem relation_ideal_eq_kernel [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (linear_combination_monomials_algebraic_number_theory_minkowski (σ x)) = x) :
    Ideal.span (Set.range (relation_polynomial_algebraic_number_theory_minkowski s σ)) = kernel_eval_map s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact relation_in_kernel s σ hσ p
  · obtain ⟨c, hc⟩ := exists_reduction_mod_relation_ideal s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (relation_polynomial_algebraic_number_theory_minkowski s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact relation_in_kernel s σ hσ p) hQ
      rwa [kernel_eval_map, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [kernel_eval_map, RingHom.mem_ker] at hP
    have unitary_inverse_product : aeval s (linear_combination_monomials_algebraic_number_theory_minkowski c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (kernel_element_in_relation_ideal s σ c unitary_inverse_product)
    rwa [sub_add_cancel] at this

private theorem product_difference_bound_algebraic_number_theory_minkowski_2 {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : mv_poly_weight_bounded ℓ c B) :
    bounded_degree_coeff_condition ℓ 2 (squarefree_monomial J * squarefree_monomial J' - linear_combination_monomials_algebraic_number_theory_minkowski c) (Real.exp (2 * ℓ * r) + B) := by
  have H_product_rule : squarefree_monomial J * squarefree_monomial J' = monomial (indicator_finsupp_algebraic_number_theory_minkowski_2 J + indicator_finsupp_algebraic_number_theory_minkowski_2 J') 1 := by
    simp [squarefree_monomial]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, H_product_rule, coeff_monomial] at hμ
    by_cases h : indicator_finsupp_algebraic_number_theory_minkowski_2 J + indicator_finsupp_algebraic_number_theory_minkowski_2 J' = μ
    · subst h
      simp only [Finsupp.add_apply, monomial_mem_indicator]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, indicator_finsupp_algebraic_number_theory_minkowski_2 K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [monomial_mem_indicator]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (coeff_zero_outside_support_algebraic_number_theory_minkowski c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (indicator_finsupp_algebraic_number_theory_minkowski_2 J + indicator_finsupp_algebraic_number_theory_minkowski_2 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, monomial_degree_eq_card, monomial_degree_eq_card]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, H_product_rule, Int.cast_sub]
    calc _ ≤ (|(((monomial (indicator_finsupp_algebraic_number_theory_minkowski_2 J + indicator_finsupp_algebraic_number_theory_minkowski_2 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((linear_combination_monomials_algebraic_number_theory_minkowski c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (coeff_degree_bound_algebraic_number_theory_minkowski hc hB μ)

private theorem valuation_additive_on_finset_sum_weighted_degree_support {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, mv_poly_weight_bounded ℓ (L i) B) (hA : 0 ≤ A) :
    mv_poly_weight_bounded ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp

private theorem product_house_bound_algebraic_number_theory_minkowski [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem discr_nonneg [NumberField F] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem polynomial_inequality_bound_algebraic_number_theory_minkowski_2 {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (h_log_height_nonneg_3 : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have modular_difference_expression_derivative : d ≤ d ^ 2 := by nlinarith
  have valuation_compat : R ≤ R ^ 2 := by nlinarith
  have h_sum_in_span : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have h_six_le_e : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have fourier_parity : 1 ≤ E := by linarith
  have linear_bound_sq : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ fourier_parity (by norm_num)
  have h_iterate_product_bound : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ fourier_parity (by norm_num)
  have h_pow_ineq_3 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith

theorem secondary_implication_chain_result_1 : secondary_implication_chain_algebraic_number_theory_minkowski_2 := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := good_basis_exists_instance F
  choose L h_fderiv_dot h_l_zero_2 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (linear_combination_monomials_algebraic_number_theory_minkowski (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (linear_combination_monomials_algebraic_number_theory_minkowski (L i)) = ω i := fun i => by
      rw [aeval_linear_combination_eq_sum, ← eq_sum_products, h_fderiv_dot]
    calc aeval s (linear_combination_monomials_algebraic_number_theory_minkowski (σ x)) = ((aeval s).toLinearMap ∘ₗ linear_combination_monomials_algebraic_number_theory_minkowski)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ linear_combination_monomials_algebraic_number_theory_minkowski) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨relation_polynomial_algebraic_number_theory_minkowski s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact relation_ideal_eq_kernel s σ hσ
  obtain ⟨hℓ, ell_r_le_ell_r, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := house_bound_algebraic_number_theory_minkowski F
  set R := Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp discr_nonneg
  have implies_euclidean_plane : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have eight_le_e : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (log_three_times_bound_plus_house F) = 6 * d ^ 2 * R ^ 2 := by
      rw [log_three_times_bound_plus_house, Real.exp_add, Real.exp_log (by unfold approximation_constant; positivity),
        approximation_constant]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change bounded_degree_coeff_condition ℓ 2 (relation_polynomial_algebraic_number_theory_minkowski s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have h_antidiag_card_bound : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((product_house_bound_algebraic_number_theory_minkowski s hP.house_bounded_by_infinite_places_place_valuation_product_bounds J).trans (Real.exp_le_exp.2 (h_antidiag_card_bound J)))
          ((product_house_bound_algebraic_number_theory_minkowski s hP.house_bounded_by_infinite_places_place_valuation_product_bounds J').trans (Real.exp_le_exp.2 (h_antidiag_card_bound J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have h_val_ge_one : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : mv_poly_weight_bounded ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [h_val_ge_one]
    refine valuation_additive_on_finset_sum_weighted_degree_support _ _ (fun i => hω.repr_coeff_bound x i) (fun i K => (h_l_zero_2 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [implies_euclidean_plane]
    gcongr
    exact hω.house_bounded_by_infinite_places_place_valuation_product_bounds i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have coefficients_realizable_as_mvpolynomials := product_difference_bound_algebraic_number_theory_minkowski_2 hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change bounded_degree_coeff_condition ℓ 2 (squarefree_monomial J * squarefree_monomial J' - linear_combination_monomials_algebraic_number_theory_minkowski (σ x)) _
  refine ⟨coefficients_realizable_as_mvpolynomials.1, fun μ => (coefficients_realizable_as_mvpolynomials.2 μ).trans ?_⟩
  rw [eight_le_e]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← implies_euclidean_plane, Real.exp_le_exp]
    linarith
  have := polynomial_inequality_bound_algebraic_number_theory_minkowski_2 hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this

theorem secondary_implication_chain_result_2 : secondary_implication_chain_algebraic_number_theory_minkowski_2 := secondary_implication_chain_result_1

end bounded_height_framework.algebraic_number_theory_minkowski
