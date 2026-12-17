import Proofs.minkowski_aux_polynomials
import Proofs.bounded_finsupp_house_function

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial house_function_polynomial_bounds

section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma ring_hom_aeval_commute_algebraic_number_theory_minkowski {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : Fin r → A)
    (f : MvPolynomial (Fin r) A) :
    map φ (aeval (fun i => C (p i) + X i) f) = aeval (fun i => C (φ (p i)) + X i) (map φ f) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · ext x : 1; simp [algebraMap_eq]
  · funext i; simp

omit [NumberField F] in
private lemma map_algebraMap_aeval_identity (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    map (algebraMap (𝓞 F) F) (polynomial_evaluation_shift s P) =
      aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (Int.castRingHom F) P) := by
  rw [polynomial_evaluation_shift, aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

private lemma house_nat_cast_le_self (n : ℕ) : house (n : F) ≤ n := by
  have := house_intCast (K := F) (n : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]; simp

end Main

section def_covering_with_mass_bound
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma trace_coeff_sum_over_embeddings (σ : F →ₐ[ℚ] ℂ) (Ψ : MvPolynomial (Fin r) F) (Q : MvPolynomial (Fin
    r) ℚ)
    (one_minus_eps_commutes_with_ad : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν)) :
    map σ.toRingHom (map (algebraMap ℚ F) Q) = ∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ := by
  ext ν
  rw [coeff_map, coeff_map, coeff_sum, one_minus_eps_commutes_with_ad]
  simp only [coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, eq_ratCast, trace_eq_sum_embeddings_2]
  rfl

private lemma eval2_sigma_aeval_identity (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r)
    ℤ) :
    eval₂ (τ.toRingHom.comp (Int.castRingHom F)) (fun j => σ ((s j : 𝓞 F) : F)) P =
      σ ((aeval s P : 𝓞 F) : F) := by
  have h := eval₂_comp_left (σ.toRingHom.comp (algebraMap (𝓞 F) F)) (algebraMap ℤ (𝓞 F)) s P
  rw [aeval_def]
  have h2 : (σ.toRingHom.comp (algebraMap (𝓞 F) F)).comp (algebraMap ℤ (𝓞 F)) =
      τ.toRingHom.comp (Int.castRingHom F) := RingHom.ext_int _ _
  rw [h2] at h
  exact h.symm

open Classical in
private lemma constant_coeff_orthogonality (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (h_matrix_identity_3 : ∀ i j, Algebra.trace ℚ F (b' i * ((tensor_table_evaluate s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (h_aeval_eq_8 : ∀ i, aeval s (Pi i) = tensor_table_evaluate s (c
        i)) :
    constantCoeff (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i)
      (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0
          := by
  classical
  rw [constant_coeff_aeval_eq_eval_house_function_polynomial_bounds, eval_map,
    ← dual_basis_embeddings_orthogonality (fun i => ((tensor_table_evaluate s (c i) : 𝓞 F) : F)) b' h_matrix_identity_3 σ τ]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval2_sigma_aeval_identity, h_aeval_eq_8]
  rfl

omit [NumberField F] in
private lemma aeval_product_expansion (σ : F →+* ℂ) (p : Fin r → F) (a : (Fin r →₀ ℕ) → F) (S : Finset (Fin
    r →₀ ℕ)) :
    aeval (fun i => C (σ (p i)) + X i) (map σ (∑ μ ∈ S, C (a μ) * ∏ i, (X i - C (p i)) ^ μ i)) =
      ∑ μ ∈ S, monomial μ (σ (a μ)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [map_mul, map_prod, map_pow, map_sub, map_X, map_C, aeval_X, aeval_C, algebraMap_eq,
    add_sub_cancel_left]
  rw [monomial_eq, Finsupp.prod_fintype]
  intro i; simp

private lemma coeff_aeval_trace_polynomial (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (h_matrix_identity_3 : ∀ i j, Algebra.trace ℚ F (b' i * ((tensor_table_evaluate s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (h_aeval_eq_8 : ∀ i, aeval s (Pi i) = tensor_table_evaluate s (c i))
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = bernstein_weighted_term m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)
    (Q : MvPolynomial (Fin r) ℚ) (one_minus_eps_commutes_with_ad : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν))
    (μ : Fin r →₀ ℕ) (hμ : μ.degree < m) :
    (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (algebraMap ℚ F) Q)).coeff μ =
      ((η.coeff μ : 𝓞 F) : F) := by
  classical
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply σ.toRingHom.injective
  obtain ⟨T, hT⟩ : ∃ T : MvPolynomial (Fin r) ℂ →+* MvPolynomial (Fin r) ℂ,
      T = (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i) :
        MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ).toRingHom := ⟨_, rfl⟩
  have h1 : σ.toRingHom ((aeval (fun i => C ((s i : 𝓞 F) : F) + X i)
      (map (algebraMap ℚ F) Q)).coeff μ) = (T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ)).coeff μ := by
    rw [← coeff_map, ring_hom_aeval_commute_algebraic_number_theory_minkowski, trace_coeff_sum_over_embeddings σ Ψ Q one_minus_eps_commutes_with_ad, hT]
    rfl
  have h2 : T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ) = ∑ τ : F →ₐ[ℚ] ℂ,
      bernstein_weighted_term m (T (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) *
        T (map τ.toRingHom (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hΨ, map_mul, map_mul, bernstein_term_commutes_with_ring_hom, bernstein_term_commutes_with_ring_hom]
  have hcc : ∀ τ : F →ₐ[ℚ] ℂ, constantCoeff (T (map τ.toRingHom
      (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0 := by
    intro τ
    rw [hT]
    exact constant_coeff_orthogonality σ τ s c b' h_matrix_identity_3 Pi h_aeval_eq_8
  rw [h1, h2, coeff_sum, Finset.sum_eq_single σ]
  · rw [constant_coeff_trunc_mul_unit m hm (by rw [hcc]; simp) _ μ hμ, hT]
    erw [aeval_product_expansion σ.toRingHom (fun i => ((s i : 𝓞 F) : F)) (fun μ => ((η.coeff μ : 𝓞 F) :
        F))]
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h0 : η.coeff μ = 0 := by
        by_contra h'
        exact h (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h', hμ⟩)
      simp [h0]
  · intro τ _ hτ
    rw [constant_coeff_trunc_mul_vanishes m (by rw [hcc]; simp [hτ]) _ μ hμ]
    simp
  · intro h; exact absurd (Finset.mem_univ σ) h
end def_covering_with_mass_bound

section lifting_structure_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma degree_bound_truncated_polynomial (m : ℕ) (s : Fin r → 𝓞 F) (b' : Fin (finrank ℚ F) → F)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (hPi : ∀ i j, (Pi i).degreeOf j ≤ 1)
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = bernstein_weighted_term m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) :
    ∀ ν ∈ Ψ.support, ∀ i, ν i ≤ 3 * m := by
  have degree_of_bound : ∀ i, (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)).degreeOf i ≤ 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [degreeOf_le_iff]
    intro ν hν
    exact (monomial_le_degreeOf i (support_map_subset _ _ hν)).trans (hPi j i)
  have h_degree_bound_53 : ∀ i, (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i).degreeOf i ≤ m - 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun μ hμ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    have h1 : ∀ j, ((X j - C ((s j : 𝓞 F) : F)) ^ μ j : MvPolynomial (Fin r) F).degreeOf i ≤ μ j
        := by
      intro j
      refine (degreeOf_pow_le _ _ _).trans ?_
      have : (X j - C ((s j : 𝓞 F) : F) : MvPolynomial (Fin r) F).degreeOf i ≤ 1 := by
        refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (by rw [degreeOf_C]; omega))
        rw [degreeOf_X]; split_ifs <;> omega
      calc μ j * _ ≤ μ j * 1 := Nat.mul_le_mul_left _ this
        _ = μ j := mul_one _
    calc ∑ j, _ ≤ ∑ j, μ j := Finset.sum_le_sum fun j _ => h1 j
      _ = μ.degree := (degree_eq_sum_house_function_polynomial_bounds μ).symm
      _ ≤ m - 1 := by have := (Finset.mem_filter.mp hμ).2; omega
  intro ν hν i
  rw [hΨ] at hν
  have h1 := (monomial_le_degreeOf i hν).trans (degreeOf_mul_le i _ _)
  have := degreeOf_trunc_bound m i (degree_of_bound i)
  have := h_degree_bound_53 i
  omega

private lemma house_bound_linear_combination_algebraic_number_theory_minkowski (ℓ G : ℝ) (hG : 0 < G) (b' : Fin (finrank ℚ F) → F)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ)
    (hPi : ∀ i, bounded_degree_coeff_condition ℓ 1 (Pi i) (2 * G)) :
    house_degree_weighted_sum ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) ≤ 8 * finrank ℚ F * 2 ^ r := by
  refine (house_finsum_le _ _ _).trans ?_
  calc ∑ i, house_degree_weighted_sum ℓ (C (b' i) * map (Int.castRingHom F) (Pi i))
      ≤ ∑ _i : Fin (finrank ℚ F), (4 / G) * (2 ^ r * (2 * G)) := by
        refine Finset.sum_le_sum fun i _ => (house_weight_C_mul_le_mul _ _ _).trans ?_
        have h1 := house_weight_map_int_le_bound (F := F) ℓ 1 (Pi i) (2 * G) (hPi i)
        have h2 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
        norm_num at h1
        exact mul_le_mul h2 h1 (house_nonneg_house_function_norm_inequality _ _) (div_nonneg (by norm_num) hG.le)
    _ = 8 * finrank ℚ F * 2 ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring

private lemma house_bound_truncated_power (ℓ : ℝ) (m : ℕ) (hm : 1 ≤ m) (L : MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (bernstein_weighted_term m L) ≤ (1 + 2 * house_degree_weighted_sum ℓ L) ^ (2 * m - 1) := by
  have abs_norm_ne_zero_2 := house_nonneg_house_function_norm_inequality ℓ L
  have h_weighted_sum_2 : house_degree_weighted_sum ℓ (1 - L) ≤ 1 + house_degree_weighted_sum ℓ L :=
    (house_sub_le _ _ _).trans (by linarith [house_norm_one_le (F := F) (r := r) ℓ])
  have house_poly_bounds := house_nonneg_house_function_norm_inequality ℓ (1 - L)
  have log_height_bound_2 : ∀ k, house_degree_weighted_sum ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
      ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) ≤
      house_degree_weighted_sum ℓ L ^ k * house_degree_weighted_sum ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
    intro k
    rw [← map_natCast (C : F →+* MvPolynomial (Fin r) F), mul_comm]
    refine (house_weight_C_mul_le_mul _ _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul ?_ (house_nat_cast_le_self _) (house_nonneg _) (by positivity)
    refine (house_weight_mul_le_mul _ _ _).trans ?_
    exact mul_le_mul (gauss_norm_pow _ _ _) (gauss_norm_pow _ _ _) (house_nonneg_house_function_norm_inequality _ _)
      (pow_nonneg (house_nonneg_house_function_norm_inequality _ _) _)
  rw [bernstein_weighted_term]
  calc _ ≤ ∑ k ∈ Finset.Ico m (2 * m), house_degree_weighted_sum ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) := house_finsum_le _ _ _
    _ ≤ ∑ k ∈ Finset.Ico m (2 * m),
        house_degree_weighted_sum ℓ L ^ k * house_degree_weighted_sum ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) :=
        Finset.sum_le_sum fun k _ => log_height_bound_2 k
    _ ≤ ∑ k ∈ Finset.range (2 * m - 1 + 1),
        house_degree_weighted_sum ℓ L ^ k * house_degree_weighted_sum ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ = (house_degree_weighted_sum ℓ L + house_degree_weighted_sum ℓ (1 - L)) ^ (2 * m - 1) := (add_pow _ _ _).symm
    _ ≤ (1 + 2 * house_degree_weighted_sum ℓ L) ^ (2 * m - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _

private lemma house_bound_interpolation_product (ℓ B : ℝ) (hB : 0 ≤ B) (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (η : MvPolynomial (Fin r) (𝓞 F))
    (hη : coefficient_height_bound_algebraic_number_theory_minkowski_2 ℓ m η B) :
    house_degree_weighted_sum ℓ (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤ m ^ r * (2 ^ m * B)
          := by
  refine (house_finsum_le _ _ _).trans ?_
  have hXs : ∀ i, house_degree_weighted_sum ℓ (X i - C ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := by
    intro i
    refine (house_sub_le _ _ _).trans ?_
    linarith [house_weight_X_le_exp (F := F) ℓ i, gauss_norm_constant_bound (F := F) (r := r) ℓ ((s i : 𝓞 F) : F), hsF i]
  have log_height_bound_2 : ∀ μ ∈ η.support.filter (fun μ => μ.degree < m),
      house_degree_weighted_sum ℓ (C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        2 ^ m * B := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine (house_weight_C_mul_le_mul _ _ _).trans ?_
    have H_product_rule : house_degree_weighted_sum ℓ (∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        (2 * Real.exp ℓ) ^ μ.degree := by
      rw [degree_eq_sum_house_function_polynomial_bounds, ← Finset.prod_pow_eq_pow_sum]
      refine (gauss_norm_finset_prod _ _ _).trans ?_
      exact Finset.prod_le_prod₀ (fun i _ => house_nonneg_house_function_norm_inequality _ _) fun i _ =>
        (gauss_norm_pow _ _ _).trans (pow_le_pow_left₀ (house_nonneg_house_function_norm_inequality _ _) (hXs i) _)
    calc house ((η.coeff μ : 𝓞 F) : F) * house_degree_weighted_sum ℓ _
        ≤ house ((η.coeff μ : 𝓞 F) : F) * (2 * Real.exp ℓ) ^ μ.degree :=
          mul_le_mul_of_nonneg_left H_product_rule (house_nonneg _)
      _ = 2 ^ μ.degree * (house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)) := by
          rw [mul_pow, mul_comm ℓ, Real.exp_nat_mul]; ring
      _ ≤ 2 ^ m * B :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hμm.le) (hη μ hμm)
            (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by positivity)
  have hsub : η.support.filter (fun μ => μ.degree < m) ⊆ bounded_finsupp_univ r (m - 1) := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine mem_bounded_finsupp_univ fun i => ?_
    have : μ i ≤ μ.degree := by
      rw [degree_eq_sum_house_function_polynomial_bounds]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hcard := (Finset.card_le_card hsub).trans (card_bounded_finsupp_univ (r := r) (m - 1))
  rw [Nat.sub_add_cancel hm] at hcard
  calc _ ≤ ∑ _μ ∈ η.support.filter (fun μ => μ.degree < m), 2 ^ m * B := Finset.sum_le_sum log_height_bound_2
    _ = (η.support.filter (fun μ => μ.degree < m)).card * (2 ^ m * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m ^ r * (2 ^ m * B) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hB)
        exact_mod_cast hcard

private lemma two_pow_n_le_exp_n_algebraic_number_theory_minkowski (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma house_bound_of_evaluated_mv_poly (m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (hℓ : 0 ≤ ℓ) (ell_r_le_ell_r : ℓ * r ≤ Λ)
    (hr : (r : ℝ) ≤ Λ) (R : MvPolynomial (Fin r) F) (hR : R.support ⊆ bounded_finsupp_univ r (3 * m))
    (h_sign_order_bounds : ∀ ν ∈ R.support, ν.degree ≤ r * (3 * m)) (h_transform_set_2 : ∀ ν, house (R.coeff ν) ≤ 1 / 2) :
    house_degree_weighted_sum ℓ (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R) ≤ Real.exp (10 * m * Λ) := by
  refine (aeval_weight_bound _ _ _).trans ?_
  have hg : ∀ i, house_degree_weighted_sum ℓ (C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := fun i => (gauss_norm_triangle_ineq _ _ _).trans
    (by linarith [house_weight_X_le_exp (F := F) ℓ i, gauss_norm_constant_bound (F := F) (r := r) ℓ ((s i : 𝓞 F) : F),
        hsF i])
  have h_aeval_invariance : 1 ≤ 2 * Real.exp ℓ := by linarith [Real.one_le_exp hℓ]
  have log_height_bound_2 : ∀ ν ∈ R.support, house (R.coeff ν) *
      ∏ i, house_degree_weighted_sum ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))
          := by
    intro ν hν
    refine mul_le_mul (h_transform_set_2 ν) ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (house_nonneg_house_function_norm_inequality _ _) _)
      (by norm_num)
    calc ∏ i, house_degree_weighted_sum ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ ∏ i, (2 * Real.exp ℓ) ^ ν i :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (house_nonneg_house_function_norm_inequality _ _) _) fun i _ =>
            pow_le_pow_left₀ (house_nonneg_house_function_norm_inequality _ _) (hg i) _
      _ = (2 * Real.exp ℓ) ^ ν.degree := by rw [degree_eq_sum_house_function_polynomial_bounds, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := pow_le_pow_right₀ h_aeval_invariance (h_sign_order_bounds ν hν)
  have hcard : (R.support.card : ℝ) ≤ (3 * m + 1) ^ r := by
    exact_mod_cast (Finset.card_le_card hR).trans (card_bounded_finsupp_univ _)
  have hA : ((3 * m + 1 : ℝ)) ^ r ≤ Real.exp (3 * m * r) := by
    rw [show (3 * m * r : ℝ) = r * (3 * m) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * m : ℝ)]) r
  have etale_lifting_3 : (2 * Real.exp ℓ) ^ (r * (3 * m)) ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have := two_pow_n_le_exp_n_algebraic_number_theory_minkowski (r * (3 * m))
    calc (2 : ℝ) ^ (r * (3 * m)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ)
        ≤ Real.exp ((r * (3 * m) : ℕ)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp (3 * m * r + 3 * m * (ℓ * r)) := by rw [← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
          gcongr
  have hΛ : 0 ≤ Λ := le_trans (Nat.cast_nonneg r) hr
  calc ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, house_degree_weighted_sum ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i
      ≤ ∑ w_sum_index ∈ R.support, 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m)) := Finset.sum_le_sum log_height_bound_2
    _ = R.support.card * (1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (3 * m * r) * (1 / 2 * Real.exp (3 * m * r + 3 * m * Λ)) := by
        gcongr
        exact hcard.trans hA
    _ ≤ Real.exp (3 * m * r) * Real.exp (3 * m * r + 3 * m * Λ) := by
        gcongr; linarith [(Real.exp_pos (3 * m * r + 3 * m * Λ)).le]
    _ = Real.exp (6 * m * r + 3 * m * Λ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (10 * m * Λ) := by
        gcongr
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

private lemma degree_exp_bound (m : ℕ) (hm : 1 ≤ m) :
    (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m)) ≤
      Real.exp (30 * m ^ 3 * (r + scaled_convolution_partition_identity F)) := by
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_finrank_pos := finrank_le_exp (F := F)
  have local_cont_diff_congruence : (2 : ℝ) ≤ scaled_convolution_partition_identity F := by exact_mod_cast dual_prop_three_at_least_two (F := F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have radius_bound_3 := two_pow_n_le_exp_n_algebraic_number_theory_minkowski r
  have module_hom := two_pow_n_le_exp_n_algebraic_number_theory_minkowski m
  have h32 := two_pow_n_le_exp_n_algebraic_number_theory_minkowski 5
  have ha : 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ Real.exp (5 + r + scaled_convolution_partition_identity F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F * 2 ^ r := by
      have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    calc 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ 2 ^ 5 * (2 ^ r * finrank ℚ F) := by nlinarith
      _ ≤ Real.exp 5 * (Real.exp r * Real.exp (scaled_convolution_partition_identity F)) := by
          gcongr
          · simpa using h32
      _ = Real.exp (5 + r + scaled_convolution_partition_identity F) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h_tj_pow_mem : (1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r) ^ (2 * m - 1) ≤
      Real.exp (2 * m * (5 + r + scaled_convolution_partition_identity F)) := by
    calc _ ≤ Real.exp (5 + r + scaled_convolution_partition_identity F) ^ (2 * m - 1) := pow_le_pow_left₀ (by positivity) ha _
      _ = Real.exp (((2 * m - 1 : ℕ) : ℝ) * (5 + r + scaled_convolution_partition_identity F)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2 * m * (5 + r + scaled_convolution_partition_identity F)) := by
          gcongr
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have h_m_le_n_2 : (m : ℝ) ^ r ≤ Real.exp (m * r) := by
    rw [show (m * r : ℝ) = r * m by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  calc (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))
      ≤ Real.exp (scaled_convolution_partition_identity F) * (Real.exp (2 * m * (5 + r + scaled_convolution_partition_identity F)) *
          (Real.exp (m * r) * Real.exp m)) := by
        gcongr
    _ = Real.exp (scaled_convolution_partition_identity F + 2 * m * (5 + r + scaled_convolution_partition_identity F) + m * r + m) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (30 * m ^ 3 * (r + scaled_convolution_partition_identity F)) := by
        gcongr
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have exponential_inverse_for_level_two : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm1
        have hmm : (m : ℝ) ≤ m ^ 3 := by nlinarith
        nlinarith
end lifting_structure_weighted_triple_approximation

theorem prop_implication_e_proved : prop_implication_e_algebraic_number_theory_minkowski := by
  intro hNF F _ _ r m s ℓ Λ B hP hB η hη
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun μ h => absurd h (Nat.not_lt_zero _), fun i => by simp, fun μ => ?_⟩
    have h0 : (0 : MvPolynomial (Fin r) ℤ).coeff μ = 0 := rfl
    rw [h0, Int.cast_zero, abs_zero, zero_mul]
    positivity
  obtain ⟨c, G, hG, ⟨-, b', h_matrix_identity_3, hb'⟩, hw⟩ := hP.frame
  have hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ := hP.abs_le_mul_height_one
  have hlift := (hNF F r 1 1 m s ℓ (2 * G) (2 * G) hsF).2.2
  choose Pi choose_lift h_aeval_eq_8 using fun i => hlift (c i) (hw i)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MvPolynomial (Fin r) F,
      Ψ = bernstein_weighted_term m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
        ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin r) ℚ,
    Q = ∑ ν ∈ Ψ.support, monomial ν (Algebra.trace ℚ F (Ψ.coeff ν)) := ⟨_, rfl⟩
  obtain ⟨P, h_p_def_2⟩ : ∃ P : MvPolynomial (Fin r) ℤ,
    P = ∑ ν ∈ Ψ.support, monomial ν (round (Algebra.trace ℚ F (Ψ.coeff ν))) := ⟨_, rfl⟩
  have one_minus_eps_commutes_with_ad : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν) := by
    intro ν
    rw [hQ, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero]
  have hPc : ∀ ν, P.coeff ν = round (Algebra.trace ℚ F (Ψ.coeff ν)) := by
    intro ν
    rw [h_p_def_2, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero, round_zero]
  have degree_bound_truncated := degree_bound_truncated_polynomial m s b' Pi (fun i => (choose_lift i).1) η Ψ hΨ
  have total_degree_bound_6 : ∀ ν ∈ Ψ.support, ν.degree ≤ r * (3 * m) := by
    intro ν hν
    rw [degree_eq_sum_house_function_polynomial_bounds]
    calc ∑ i, ν i ≤ ∑ _i : Fin r, 3 * m := Finset.sum_le_sum fun i _ => degree_bound_truncated ν hν i
      _ = r * (3 * m) := by simp
  have nonneg_l := hP.size.1
  have ell_r_le_ell_r := hP.size.2.1
  have hr : (r : ℝ) ≤ Λ := by
    linarith [hP.size.2.2, nonneg_house_function_polynomial_bounds_3 (F := F), log_nonneg_2 (F := F)]
  have house_degree_bound_2 : house_degree_weighted_sum ℓ Ψ ≤
      (1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B)) := by
    rw [hΨ]
    refine (house_weight_mul_le_mul _ _ _).trans (mul_le_mul ?_ (house_bound_interpolation_product ℓ B hB m hm s hsF η hη)
      (house_nonneg_house_function_norm_inequality _ _) (by positivity))
    refine (house_bound_truncated_power ℓ m hm _).trans (pow_le_pow_left₀ (by
      have := house_nonneg_house_function_norm_inequality ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)); positivity) ?_ _)
    linarith [house_bound_linear_combination_algebraic_number_theory_minkowski (F := F) (r := r) ℓ G hG b' hb' Pi choose_lift]
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial (Fin r) F,
    R = map (algebraMap ℚ F) Q - map (Int.castRingHom F) P := ⟨_, rfl⟩
  have h_transform_set_2 : ∀ ν, R.coeff ν = ((Q.coeff ν - P.coeff ν : ℚ) : F) := by
    intro ν
    rw [hR, coeff_sub, coeff_map, coeff_map]
    push_cast
    rfl
  have support_subset_x : R.support ⊆ Ψ.support := by
    intro ν hν
    by_contra h
    apply mem_support_iff.mp hν
    rw [h_transform_set_2, one_minus_eps_commutes_with_ad, hPc, notMem_support_iff.mp h]
    simp
  have h_house_le_half : ∀ ν, house (R.coeff ν) ≤ 1 / 2 := by
    intro ν
    rw [h_transform_set_2]
    refine (house_rational_le_abs_house_approximation_bounds _).trans ?_
    rw [hPc, ← one_minus_eps_commutes_with_ad]
    have := abs_sub_round (Q.coeff ν)
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h' ⊢
    exact h'
  have hTR := house_bound_of_evaluated_mv_poly m s ℓ Λ hsF nonneg_l ell_r_le_ell_r hr R
    (fun ν hν => mem_bounded_finsupp_univ (degree_bound_truncated ν (support_subset_x hν))) (fun ν hν => total_degree_bound_6 ν (support_subset_x hν)) h_house_le_half
  refine ⟨P, fun μ hμ => ?_, ⟨fun i => ?_, fun ν => ?_⟩⟩
  · have hcoe : (((η - polynomial_evaluation_shift s P).coeff μ : 𝓞 F) : F) =
        (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R).coeff μ := by
      rw [coeff_sub, hR, map_sub, coeff_sub,
        coeff_aeval_trace_polynomial m hm s c b' h_matrix_identity_3 Pi h_aeval_eq_8 η Ψ hΨ Q one_minus_eps_commutes_with_ad μ hμ, ← map_algebraMap_aeval_identity, coeff_map]
      push_cast
      rfl
    rw [hcoe]
    exact (house_term_le_sum _ _ _).trans hTR
  · rw [degreeOf_le_iff]
    intro ν hν
    refine (degree_bound_truncated ν ?_ i).trans (by omega)
    by_contra h
    apply mem_support_iff.mp hν
    rw [hPc, notMem_support_iff.mp h, map_zero, round_zero]
  · by_cases hν : ν ∈ Ψ.support
    · rw [hPc]
      have hq := trace_bound_by_house (Ψ.coeff ν)
      have h_approx_bound_21 : |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤
          |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)| + 1 / 2 := by
        have h1 := abs_sub_round (Algebra.trace ℚ F (Ψ.coeff ν))
        have h2 : |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ) -
            ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤ 1 / 2 := by
          have h_coeff_eq_15 := (Rat.cast_le (K := ℝ)).mpr h1
          push_cast at h_coeff_eq_15
          exact h_coeff_eq_15
        have h3 := abs_sub_abs_le_abs_sub ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)
          ((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)
        rw [abs_sub_comm] at h3
        linarith
      have hN := (house_term_le_sum ℓ Ψ ν).trans house_degree_bound_2
      have exp_nilpotent_intertiner : Real.exp (ℓ * ν.degree) ≤ Real.exp (3 * m * Λ) := by
        apply Real.exp_le_exp.mpr
        have h1 : (ν.degree : ℝ) ≤ r * (3 * m) := by exact_mod_cast total_degree_bound_6 ν hν
        calc ℓ * ν.degree ≤ ℓ * (r * (3 * m)) := mul_le_mul_of_nonneg_left h1 nonneg_l
          _ = 3 * m * (ℓ * r) := by ring
          _ ≤ 3 * m * Λ := by gcongr
      have hK := degree_exp_bound (F := F) (r := r) m hm
      have h_e_eq_zero := Real.exp_pos (ℓ * ν.degree)
      have h_alg_indep_apply := house_nonneg (Ψ.coeff ν)
      calc |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| * Real.exp (ℓ * ν.degree)
          ≤ (finrank ℚ F * house (Ψ.coeff ν) + 1 / 2) * Real.exp (ℓ * ν.degree) :=
            mul_le_mul_of_nonneg_right (by linarith) h_e_eq_zero.le
        _ = finrank ℚ F * (house (Ψ.coeff ν) * Real.exp (ℓ * ν.degree)) +
            1 / 2 * Real.exp (ℓ * ν.degree) := by ring
        _ ≤ finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B))) +
            1 / 2 * Real.exp (3 * m * Λ) := by gcongr
        _ = (finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))) * B +
            1 / 2 * Real.exp (3 * m * Λ) := by ring
        _ ≤ Real.exp (30 * m ^ 3 * (r + scaled_convolution_partition_identity F)) * B + Real.exp (3 * m * Λ) := by
            gcongr
            linarith [Real.exp_pos (3 * m * Λ)]
    · rw [hPc, notMem_support_iff.mp hν, map_zero, round_zero, Int.cast_zero, abs_zero, zero_mul]
      positivity

end bounded_height_framework.algebraic_number_theory_minkowski
