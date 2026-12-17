module
public import Proofs.homogeneous_poly_substitution

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds Module Polynomial IntermediateField
open scoped Polynomial.Bivariate

private theorem equiv_mv_poly_coeff_decomp {R : Type*} [CommSemiring R] (G : R[X][Y]) (m : Fin 2 →₀ ℕ) :
    (Bivariate.equivMvPolynomial R G).coeff m = (G.coeff (m 1)).coeff (m 0) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial i a =>
      have hm : Bivariate.equivMvPolynomial R (monomial j (monomial i a)) =
          MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) a := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_mul, map_pow,
          map_pow, Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X,
          Bivariate.equivMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
      have hs : Finsupp.single 0 i + Finsupp.single 1 j = m ↔ i = m 0 ∧ j = m 1 := by
        constructor
        · rintro rfl
          simp
        · rintro ⟨rfl, rfl⟩
          ext k
          fin_cases k <;> simp
      rw [hm, MvPolynomial.coeff_monomial, coeff_monomial]
      simp only [hs]
      by_cases h2 : j = m 1 <;> simp [h2, coeff_monomial, and_comm]

theorem height_bound_for_bivariate_root {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {x y : K}
    {G : F[X][Y]} (h : transcendental_pair_structure x y G) {n : ℕ} (hn : poly_degree_le n G) {B : ℝ}
    (hB : ∀ i j, ht ((G.coeff j).coeff i) ≤ B) : exists_bounded_irreducible_poly F K n ((n + 1) ^ 2 * B) := by
  have := h.finite_dimensional_extension_adjoin_eval_coefficients
  have hirr : Irreducible G := by
    refine h.monic.irreducible_of_irreducible_map
      (aeval (AdjoinSimple.gen F x) : F[X] →ₐ[F] F⟮x⟯).toRingHom G ?_
    rw [← h.power_basis_setup_minpoly_eq]
    exact minpoly.irreducible (IsIntegral.of_finite _ _)
  have hB0 : 0 ≤ B := (ht_nonneg_valuation_height_bounds_5 _).trans (hB 0 0)
  have hcard : (Bivariate.equivMvPolynomial F G).support.card ≤ (n + 1) ^ 2 := by
    calc _ ≤ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => (m 0, m 1)) (fun m hm => ?_) fun m _ m' _ hmm => ?_
          · rw [Finset.mem_coe, MvPolynomial.mem_support_iff, equiv_mv_poly_coeff_decomp] at hm
            have := hn _ _ hm
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
            omega
          · simp only [Prod.mk.injEq] at hmm
            ext k
            fin_cases k
            exacts [hmm.1, hmm.2]
      _ = (n + 1) ^ 2 := by simp [sq]
  refine ⟨![x, y], Bivariate.equivMvPolynomial F G, ?_, (MulEquiv.irreducible_iff _).2 hirr, ?_, ?_, ?_⟩
  · rw [Matrix.range_cons_cons_empty]
    exact h.adjoin_conjugate_ranges_is_top
  · have hc : (MvPolynomial.aeval ![x, y]).comp
        (Bivariate.equivMvPolynomial F : F[X][Y] →ₐ[F] MvPolynomial (Fin 2) F) = aevalAeval x y := by
      ext <;> simp
    exact (DFunLike.congr_fun hc G).trans h.aeval_eq_zero
  · refine Finset.sup_le fun m hm => ?_
    rw [MvPolynomial.mem_support_iff, equiv_mv_poly_coeff_decomp] at hm
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
    exact hn _ _ hm
  · calc _ ≤ ∑ _m ∈ (Bivariate.equivMvPolynomial F G).support, B :=
          Finset.sum_le_sum fun m _ => by rw [equiv_mv_poly_coeff_decomp]; exact hB _ _
      _ ≤ (n + 1) ^ 2 * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0

private theorem exists_bounded_irreducible_poly.mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : exists_bounded_irreducible_poly F K n B) (hB : B ≤ B') : exists_bounded_irreducible_poly F K n B' := by
  obtain ⟨z, G, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, G, h1, h2, h3, h4, h5.trans hB⟩

private theorem height_bound_with_auxiliary_data {g d : ℕ} (hg : 2 ≤ g) {c : ℕ}
    (la : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c + 1)) : ∃ C : ℝ,
      ∀ (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d) (J : ℝ) (e : Fin (quadratic_in_m_t g d) → X.K), X.bounded_generation_structure J e →
        (∃ G, X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) → exists_bounded_irreducible_poly X.F X.K (8 * g - 8) (C * max 1 J) := by
  by_contra hcon
  push Not at hcon
  choose X J e he hG hno using fun n : ℕ => hcon n
  obtain ⟨G, -, -, h_order_monotone⟩ := existence_monic_polynomial_family hg he hG
  obtain ⟨C0, -, hC⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.bivariate_coefficient_height_bound G
  obtain ⟨o, ho⟩ := exists_nat_ge ((((8 * g - 8 : ℕ) : ℝ) + 1) ^ 2 * C0)
  refine hno o ((height_bound_for_bivariate_root (h_order_monotone o).poly_c_g_satisfies_condition ((h_order_monotone o).good_polynomial_divisibility hg)
    fun i j => hC i j o).mono ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ho (zero_le_one.trans (le_max_left _ _))

theorem uniform_height_bound_linear_recurrence_and_polynomial_bounds {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d) (J : ℝ) (e : Fin (quadratic_in_m_t g d) → X.K), X.bounded_generation_structure J e →
      exists_bounded_irreducible_poly X.F X.K (8 * g - 8) (C * max 1 J) := by
  choose C hC using fun la : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (8 * (8 * g - 8) ^ 4 + 1) =>
    height_bound_with_auxiliary_data hg la
  refine ⟨∑ la, max 0 (C la), Finset.sum_nonneg fun _ _ => le_max_left _ _, fun X J e he => ?_⟩
  obtain ⟨la, -, G, -, hG, -⟩ := geometric_setup_linear_recurrence_and_polynomial_bounds.existence_of_two_polynomials_with_bounded_height (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  refine (hC la X J e he ⟨G, hG⟩).mono (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _)))
  exact (le_max_right 0 (C la)).trans
    (Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ la))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
