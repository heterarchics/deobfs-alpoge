module
public import Proofs.torsion_bound_weierstrass
public import Proofs.truncated_poly_valuation
public import Proofs.height_one_weight_valuation

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open Polynomial diophantine_approximation_height_bounds IsDedekindDomain NumberField

private lemma valuation_to_max_one_formula {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    max 1 (w.valuation L x) = WithZero.exp (-min 0 (valuation_log_at w x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  · have h0 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    conv_lhs => rw [← WithZero.exp_log h0, ← WithZero.exp_zero]
    rw [valuation_log_at]
    rcases le_total 0 (WithZero.log (w.valuation L x)) with h | h
    · rw [max_eq_right (WithZero.exp_le_exp.2 h), min_eq_right (neg_nonpos.2 h), neg_neg]
    · rw [max_eq_left (WithZero.exp_le_exp.2 h), min_eq_left (neg_nonneg.2 h), neg_zero]

private lemma valuation_le_one_of_integral {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {y : L} (hy : IsIntegral ℤ y) : w.valuation L y ≤ 1 :=
  w.valuation_le_one (K := L) (⟨y, hy⟩ : 𝓞 L)

private lemma eval_eq_coeff_comp_shift {K : Type*} [Field K] (c : K[X]) (x : K) (k : ℕ)
    (h : (X - C x) ^ k ∣ c) : (c /ₘ (X - C x) ^ k).eval x = (c.comp (X + C x)).coeff k := by
  have hm : ((X - C x) ^ k).Monic := (monic_X_sub_C x).pow k
  have hc : c = (X - C x) ^ k * (c /ₘ (X - C x) ^ k) := by
    conv_lhs => rw [← modByMonic_add_div c ((X - C x) ^ k)]
    rw [(modByMonic_eq_zero_iff_dvd hm).2 h, zero_add]
  set q := c /ₘ (X - C x) ^ k
  rw [hc, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul']
  simp [coeff_zero_eq_eval_zero, eval_comp]

private lemma valuation_coeff_comp_bound {L : Type} {R : Type*} [Field L] [NumberField L] [CommRing R]
    (w : HeightOneSpectrum (𝓞 L)) (θ : R →+* L) (hθ : ∀ x, IsIntegral ℤ (θ x))
    (P : MvPolynomial (Fin 2) R) (a : ℕ) (h₀ : P.degreeOf 0 ≤ a) (h₁ : P.degreeOf 1 ≤ a)
    (x₀ x₁ : L) (k : ℕ) :
    w.valuation L (((MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] P).comp (X + C x₁)).coeff k) ≤
      WithZero.exp (-min 0 (valuation_log_at w x₀)) ^ a * WithZero.exp (-min 0 (valuation_log_at w x₁)) ^ a := by
  have house_pow_le_pow_house : ∀ (x : L) (n : ℕ), n ≤ a →
      w.valuation L x ^ n ≤ WithZero.exp (-min 0 (valuation_log_at w x)) ^ a := fun x n hn => by
    rw [← valuation_to_max_one_formula]
    exact (pow_le_pow_left' (le_max_right _ _) n).trans (pow_le_pow_right' (le_max_left _ _) hn)
  have exp_nilpotent_intertiner : (MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] P).comp (X + C x₁) =
      ∑ d ∈ P.support, C (θ (P.coeff d) * x₀ ^ d 0) * (X + C x₁) ^ d 1 := by
    rw [MvPolynomial.eval₂_eq', ← coe_compRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, C_mul, C_pow, mul_assoc]
  rw [exp_nilpotent_intertiner, finsetSum_coeff]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow, map_mul, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * WithZero.exp (-min 0 (valuation_log_at w x₀)) ^ a *
        (WithZero.exp (-min 0 (valuation_log_at w x₁)) ^ a * 1) :=
        mul_le_mul' (mul_le_mul' (valuation_le_one_of_integral w (hθ _))
          (house_pow_le_pow_house _ _ ((MvPolynomial.monomial_le_degreeOf 0 hd).trans h₀)))
          (mul_le_mul' (house_pow_le_pow_house _ _ ((Nat.sub_le _ _).trans
            ((MvPolynomial.monomial_le_degreeOf 1 hd).trans h₁)))
            (valuation_le_one_of_integral w (isIntegral_natCast _)))
    _ = _ := by rw [one_mul, mul_one]

private lemma valuation_bound_to_log_inequality {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x₀ x₁ z : L) (a : ℕ)
    (h : w.valuation L z ≤
      WithZero.exp (-min 0 (valuation_log_at w x₀)) ^ a * WithZero.exp (-min 0 (valuation_log_at w x₁)) ^ a) :
    (a : ℝ) * (min 0 (valuation_log_at w x₀ : ℝ) + min 0 (valuation_log_at w x₁ : ℝ)) ≤ valuation_log_at w z := by
  set B : ℤ := a * (min 0 (valuation_log_at w x₀) + min 0 (valuation_log_at w x₁)) with b_def
  have hB : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have key : w.valuation L z ≤ WithZero.exp (-B) := by
    refine h.trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, b_def]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  have add_order_eq_n : B ≤ valuation_log_at w z := by
    by_cases h0 : w.valuation L z = 0
    · simpa [valuation_log_at, h0] using hB
    · have := (WithZero.log_le_iff_le_exp h0).2 key
      rw [valuation_log_at]
      omega
  have hcast : (a : ℝ) * (min 0 (valuation_log_at w x₀ : ℝ) + min 0 (valuation_log_at w x₁ : ℝ)) = (B : ℝ) := by
    rw [b_def]
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast add_order_eq_n

theorem schmidt_subspace_theorem_bound {M : Type} [Field M] [NumberField M]
    (w : HeightOneSpectrum (𝓞 M)) {R' : Type*} [CommRing R'] (θ : R' →+* M)
    (hθ : ∀ x, IsIntegral ℤ (θ x)) (Q : Polynomial (MvPolynomial (Fin 2) R')) (hQ : Q.Monic)
    (A p : ℕ) (total_coeff_degree : ∀ i, (Q.coeff i).degreeOf 0 ≤ (Q.natDegree - i) * A / p ∧
      (Q.coeff i).degreeOf 1 ≤ (Q.natDegree - i) * A / p)
    (x₀ x₁ : M) (e : ℕ) (log_height_division_bound : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (bivariate_polynomial_substitution θ Q x₀).coeff i)
    (y : M) (hy : (truncated_polynomial_transform (bivariate_polynomial_substitution θ Q x₀) x₁ e).IsRoot y) :
    height_one_weighted_sum p A w x₀ x₁ ≤ valuation_log_at w y := by
  classical
  set S := bivariate_polynomial_substitution θ Q x₀ with hS
  have local_smoothness : S.Monic := hQ.map _
  have h_remainder_25 : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have coeff_eval_eq_2 : ∀ i, S.coeff i = MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] (Q.coeff i) :=
    fun i => by rw [hS, bivariate_polynomial_substitution, coeff_map]; rfl
  set D := truncated_polynomial_transform S x₁ e with hD
  have h_24 : ∀ i ≤ Q.natDegree,
      D.coeff i = ((S.coeff i) /ₘ (X - C x₁) ^ ((Q.natDegree - i) * e)).eval x₁ := by
    intro i hi
    rw [hD, truncated_polynomial_transform, finsetSum_coeff, Finset.sum_eq_single i, coeff_C_mul_X_pow, h_remainder_25]
    · simp
    · intro j _ hj
      simp only [coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd h.symm hj
      · rfl
    · intro hni
      exact absurd (Finset.mem_range.2 (by omega)) hni
  have h_deg_eq_3 : D.natDegree = Q.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hD, truncated_polynomial_transform, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have := Finset.mem_range.1 hj
      simp only [coeff_C_mul_X_pow]
      split_ifs with h
      · omega
      · rfl
    · rw [h_24 _ le_rfl, Nat.sub_self, zero_mul, pow_zero, divByMonic_one, ← h_remainder_25,
        local_smoothness.coeff_natDegree, eval_one]
      exact one_ne_zero
  have h_sum_le_height : D.Monic := by
    rw [Monic, leadingCoeff, h_deg_eq_3, h_24 _ le_rfl, Nat.sub_self, zero_mul, pow_zero,
      divByMonic_one, ← h_remainder_25, local_smoothness.coeff_natDegree, eval_one]
  have hsum : min 0 (valuation_log_at w x₀ : ℝ) + min 0 (valuation_log_at w x₁ : ℝ) ≤ 0 :=
    add_nonpos (min_le_left _ _) (min_le_left _ _)
  have hB : height_one_weighted_sum p A w x₀ x₁ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum
  refine height_one_weight_root_bound w D h_sum_le_height _ hB ?_ y hy
  intro k hk
  rw [h_deg_eq_3] at hk ⊢
  rw [h_24 k hk.le, eval_eq_coeff_comp_shift _ _ _ (log_height_division_bound k), coeff_eval_eq_2]
  have hle := valuation_bound_to_log_inequality w x₀ x₁ _ _
    (valuation_coeff_comp_bound w θ hθ (Q.coeff k) _ (total_coeff_degree k).1 (total_coeff_degree k).2 x₀ x₁
      ((Q.natDegree - k) * e))
  have ha : (((Q.natDegree - k) * A / p : ℕ) : ℝ) ≤ ((Q.natDegree - k : ℕ) : ℝ) * (A / p : ℝ) := by
    have := Nat.cast_div_le (α := ℝ) (m := (Q.natDegree - k) * A) (n := p)
    rw [mul_div_assoc']
    exact_mod_cast this
  calc ((Q.natDegree - k : ℕ) : ℝ) * height_one_weighted_sum p A w x₀ x₁
      = ((Q.natDegree - k : ℕ) : ℝ) * (A / p : ℝ) *
        (min 0 (valuation_log_at w x₀ : ℝ) + min 0 (valuation_log_at w x₁ : ℝ)) := by
        rw [height_one_weighted_sum]
        ring
    _ ≤ (((Q.natDegree - k) * A / p : ℕ) : ℝ) *
        (min 0 (valuation_log_at w x₀ : ℝ) + min 0 (valuation_log_at w x₁ : ℝ)) :=
        mul_le_mul_of_nonpos_right ha hsum
    _ ≤ _ := hle

end valuation_height_bounds_4.entropy_structure
