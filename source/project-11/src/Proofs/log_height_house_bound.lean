import Proofs.bivariate_poly_homogenization

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D

variable {K : Type} [Field K] [NumberField K]

private lemma log_house_bound_by_log_height (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have h_coeff_bound_2 : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [h_coeff_bound_2.symm]; exact house_nonneg c
  rw [h_coeff_bound_2, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
  have h₁ : Real.posLog (w c) ≤ w.mult * Real.posLog (w c) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h₂ : (w.mult : ℝ) * Real.posLog (w c) ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v c) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v c))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h₃ : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c) := finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

private lemma log_height_equals_degree_times_height_height_bound_transcendence (c : K) :
    Height.logHeight₁ c = finrank ℚ K * diophantine_approximation_height_bounds.ht c := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [diophantine_approximation_height_bounds.ht, mul_div_cancel₀ _ hd.ne']

private lemma support_card_le_pow_height {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ deg_lex_monomial_order ∈ G.support, deg_lex_monomial_order 0 ≤ δ ∧ deg_lex_monomial_order 1 ≤ δ := by
    intro deg_lex_monomial_order hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun deg_lex_monomial_order ↦ (deg_lex_monomial_order 0, deg_lex_monomial_order 1)) ?_ ?_
        · intro deg_lex_monomial_order hmo
          have := hle deg_lex_monomial_order hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem clear_denominators_bounded_height (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)), 0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ deg_lex_monomial_order, Real.log (max 1 (house ((G₀.coeff deg_lex_monomial_order : 𝓞 K) : K))) ≤
          2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n quadratic_form_real_part_nonnegativity hnle h_is_integral_7 using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have h_alg_indep_apply : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have log_bound_3 : ∀ deg_lex_monomial_order, Height.logHeight₁ (G.coeff deg_lex_monomial_order) ≤ finrank ℚ K * H := fun deg_lex_monomial_order ↦ by
    rw [log_height_equals_degree_times_height_height_bound_transcendence]; exact mul_le_mul_of_nonneg_left (hH deg_lex_monomial_order) hd
  have log_le_log_height : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (quadratic_form_real_part_nonnegativity c))) (hnle c)
  set m := ∏ deg_lex_monomial_order ∈ G.support, n (G.coeff deg_lex_monomial_order) with hm
  have hm0 : 0 < m := Finset.prod_pos fun deg_lex_monomial_order _ ↦ Nat.pos_of_ne_zero (quadratic_form_real_part_nonnegativity _)
  have hint : ∀ deg_lex_monomial_order, IsIntegral ℤ ((m : K) * G.coeff deg_lex_monomial_order) := by
    intro deg_lex_monomial_order
    by_cases hmo : deg_lex_monomial_order ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul, mul_comm ((n (G.coeff deg_lex_monomial_order) : ℕ) : K),
          mul_assoc]
      exact (isIntegral_natCast _).mul (h_is_integral_7 _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun deg_lex_monomial_order ↦ ⟨(m : K) * G.coeff deg_lex_monomial_order, hint deg_lex_monomial_order⟩
  have ha : ∀ deg_lex_monomial_order, ((a deg_lex_monomial_order : 𝓞 K) : K) = m * G.coeff deg_lex_monomial_order := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ deg_lex_monomial_order ∈ G.support, MvPolynomial.monomial deg_lex_monomial_order (a deg_lex_monomial_order)
  have hG₀ : ∀ deg_lex_monomial_order, ((G₀.coeff deg_lex_monomial_order : 𝓞 K) : K) = m * G.coeff deg_lex_monomial_order := by
    intro deg_lex_monomial_order
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : deg_lex_monomial_order ∈ G.support
    · rw [Finset.sum_eq_single_of_mem deg_lex_monomial_order hmo fun b _ hb ↦ by simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have h_log_norm_bound : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ deg_lex_monomial_order ∈ G.support, Real.log (n (G.coeff deg_lex_monomial_order)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun deg_lex_monomial_order _ ↦ Nat.cast_ne_zero.mpr (quadratic_form_real_part_nonnegativity _)
      _ ≤ ∑ idx_sum ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun deg_lex_monomial_order _ ↦ (log_le_log_height _).trans (log_bound_3 deg_lex_monomial_order)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_card_le_pow_height G hδ)) (mul_nonneg hd h_alg_indep_apply)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, h_log_norm_bound, fun deg_lex_monomial_order ↦ ?_⟩
  · ext deg_lex_monomial_order
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ deg_lex_monomial_order
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff deg_lex_monomial_order)
    have hmax : max 1 ((m : ℝ) * house (G.coeff deg_lex_monomial_order)) ≤ m * max 1 (house (G.coeff deg_lex_monomial_order)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff deg_lex_monomial_order))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have nonvanishing_log_representation : Real.log (max 1 ((m : ℝ) * house (G.coeff deg_lex_monomial_order))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff deg_lex_monomial_order))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (log_house_bound_by_log_height (G.coeff deg_lex_monomial_order)).trans (log_bound_3 deg_lex_monomial_order)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 := one_le_pow₀
        (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have d_le_h : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd h_alg_indep_apply]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
