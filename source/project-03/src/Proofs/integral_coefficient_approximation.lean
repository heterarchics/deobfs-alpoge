import Proofs.homogenized_bivariate_polynomial

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module D

variable {K : Type} [Field K] [NumberField K]

private lemma log_house_bound_by_log_height (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have h_coeff_bound_4 : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [h_coeff_bound_4.symm]; exact house_nonneg c
  rw [h_coeff_bound_4, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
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

private lemma multivariate_polynomial_support_card_bound {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ monomial_product_def_monomial_vanishing ∈ G.support, monomial_product_def_monomial_vanishing 0 ≤ δ ∧ monomial_product_def_monomial_vanishing 1 ≤ δ := by
    intro monomial_product_def_monomial_vanishing hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun monomial_product_def_monomial_vanishing ↦ (monomial_product_def_monomial_vanishing 0, monomial_product_def_monomial_vanishing 1)) ?_ ?_
        · intro monomial_product_def_monomial_vanishing hmo
          have := hle monomial_product_def_monomial_vanishing hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem integral_coefficient_approximation (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ) (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)), 0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ monomial_product_def_monomial_vanishing, Real.log (max 1 (house ((G₀.coeff monomial_product_def_monomial_vanishing : 𝓞 K) : K))) ≤ 2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n quadratic_form_real_part_nonnegativity hnle h_is_integral_16 using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have h_alg_indep_apply : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have log_bound_3 : ∀ monomial_product_def_monomial_vanishing, Height.logHeight₁ (G.coeff monomial_product_def_monomial_vanishing) ≤ finrank ℚ K * H := fun monomial_product_def_monomial_vanishing ↦ by
    rw [log_height_equals_degree_times_height_height_bound_transcendence]; exact mul_le_mul_of_nonneg_left (hH monomial_product_def_monomial_vanishing) hd
  have log_le_log_height : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (quadratic_form_real_part_nonnegativity c))) (hnle c)
  set m := ∏ monomial_product_def_monomial_vanishing ∈ G.support, n (G.coeff monomial_product_def_monomial_vanishing) with hm
  have hm0 : 0 < m := Finset.prod_pos fun monomial_product_def_monomial_vanishing _ ↦ Nat.pos_of_ne_zero (quadratic_form_real_part_nonnegativity _)
  have hint : ∀ monomial_product_def_monomial_vanishing, IsIntegral ℤ ((m : K) * G.coeff monomial_product_def_monomial_vanishing) := by
    intro monomial_product_def_monomial_vanishing
    by_cases hmo : monomial_product_def_monomial_vanishing ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul, mul_comm ((n (G.coeff monomial_product_def_monomial_vanishing) : ℕ) : K), mul_assoc]
      exact (isIntegral_natCast _).mul (h_is_integral_16 _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun monomial_product_def_monomial_vanishing ↦ ⟨(m : K) * G.coeff monomial_product_def_monomial_vanishing, hint monomial_product_def_monomial_vanishing⟩
  have ha : ∀ monomial_product_def_monomial_vanishing, ((a monomial_product_def_monomial_vanishing : 𝓞 K) : K) = m * G.coeff monomial_product_def_monomial_vanishing := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ monomial_product_def_monomial_vanishing ∈ G.support, MvPolynomial.monomial monomial_product_def_monomial_vanishing (a monomial_product_def_monomial_vanishing)
  have hG₀ : ∀ monomial_product_def_monomial_vanishing, ((G₀.coeff monomial_product_def_monomial_vanishing : 𝓞 K) : K) = m * G.coeff monomial_product_def_monomial_vanishing := by
    intro monomial_product_def_monomial_vanishing
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : monomial_product_def_monomial_vanishing ∈ G.support
    · rw [Finset.sum_eq_single_of_mem monomial_product_def_monomial_vanishing hmo fun b _ hb ↦ by simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have h_log_norm_bound_2 : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ monomial_product_def_monomial_vanishing ∈ G.support, Real.log (n (G.coeff monomial_product_def_monomial_vanishing)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun monomial_product_def_monomial_vanishing _ ↦ Nat.cast_ne_zero.mpr (quadratic_form_real_part_nonnegativity _)
      _ ≤ ∑ idx_sum ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun monomial_product_def_monomial_vanishing _ ↦ (log_le_log_height _).trans (log_bound_3 monomial_product_def_monomial_vanishing)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (multivariate_polynomial_support_card_bound G hδ)) (mul_nonneg hd h_alg_indep_apply)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, h_log_norm_bound_2, fun monomial_product_def_monomial_vanishing ↦ ?_⟩
  · ext monomial_product_def_monomial_vanishing
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ monomial_product_def_monomial_vanishing
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff monomial_product_def_monomial_vanishing)
    have hmax : max 1 ((m : ℝ) * house (G.coeff monomial_product_def_monomial_vanishing)) ≤ m * max 1 (house (G.coeff monomial_product_def_monomial_vanishing)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff monomial_product_def_monomial_vanishing))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have nonvanishing_log_representation : Real.log (max 1 ((m : ℝ) * house (G.coeff monomial_product_def_monomial_vanishing))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff monomial_product_def_monomial_vanishing))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (log_house_bound_by_log_height (G.coeff monomial_product_def_monomial_vanishing)).trans (log_bound_3 monomial_product_def_monomial_vanishing)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have d_le_h : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd h_alg_indep_apply]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end bounded_height_framework.height_bound_transcendence
