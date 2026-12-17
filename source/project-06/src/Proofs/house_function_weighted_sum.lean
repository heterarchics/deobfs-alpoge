import Proofs.minkowski_aux_polynomials

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.house_function_norm_inequality
open NumberField Module MvPolynomial

section Norms
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem house_zero_eq_zero_root_height_bounds_3 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

theorem house_one_house_function_norm_inequality : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

theorem house_neg_house_function_norm_inequality (z : F) : house (-z) = house z := by
  simp only [house, map_neg, norm_neg]

theorem house_expansion (ℓ : ℝ) (η : MvPolynomial (Fin r) F)
    (s : Finset (Fin r →₀ ℕ)) (hs : η.support ⊆ s) :
    house_degree_weighted_sum ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold house_degree_weighted_sum
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, house_zero_eq_zero_root_height_bounds_3, zero_mul]

theorem house_nonneg_house_function_norm_inequality (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ house_degree_weighted_sum ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

theorem house_zero_poly_house_function_norm_inequality (ℓ : ℝ) : house_degree_weighted_sum ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [house_degree_weighted_sum]

theorem house_monomial (ℓ : ℝ) (μ : Fin r →₀ ℕ) (c : F) :
    house_degree_weighted_sum ℓ (monomial μ c : MvPolynomial (Fin r) F) = house c * Real.exp (ℓ * μ.degree) := by
  rw [house_expansion ℓ _ {μ} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial]
  simp

theorem gauss_norm_C (ℓ : ℝ) (c : F) : house_degree_weighted_sum ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, house_monomial]; simp

theorem gauss_norm_X (ℓ : ℝ) (j : Fin r) :
    house_degree_weighted_sum ℓ (X j : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  rw [X, house_monomial, house_one_house_function_norm_inequality, Finsupp.degree_single]; simp

theorem gauss_norm_triangle_ineq (ℓ : ℝ) (p q : MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (p + q) ≤ house_degree_weighted_sum ℓ p + house_degree_weighted_sum ℓ q := by
  classical
  rw [house_expansion ℓ (p + q) _ support_add,
    house_expansion ℓ p (p.support ∪ q.support) Finset.subset_union_left,
    house_expansion ℓ q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (p + q).coeff μ = p.coeff μ + q.coeff μ by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

theorem house_neg_house_function_polynomial_bounds (ℓ : ℝ) (p : MvPolynomial (Fin r) F) : house_degree_weighted_sum ℓ (-p) = house_degree_weighted_sum ℓ p := by
  unfold house_degree_weighted_sum
  rw [support_neg]
  exact Finset.sum_congr rfl fun μ _ => by rw [coeff_neg, house_neg_house_function_norm_inequality]

theorem house_sub_le (ℓ : ℝ) (p q : MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (p - q) ≤ house_degree_weighted_sum ℓ p + house_degree_weighted_sum ℓ q := by
  rw [sub_eq_add_neg, ← house_neg_house_function_polynomial_bounds ℓ q]; exact gauss_norm_triangle_ineq ℓ p (-q)

theorem house_finsum_le {ι : Type} (ℓ : ℝ) (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house_degree_weighted_sum ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_zero_poly_house_function_norm_inequality]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (gauss_norm_triangle_ineq ℓ _ _).trans (add_le_add le_rfl ih)

theorem house_weight_mul_le_mul (ℓ : ℝ) (p q : MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (p * q) ≤ house_degree_weighted_sum ℓ p * house_degree_weighted_sum ℓ q := by
  have hpq : p * q = ∑ μ ∈ p.support, ∑ ν ∈ q.support,
      monomial (μ + ν) (p.coeff μ * q.coeff ν) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => monomial_mul_monomial
  rw [hpq]
  refine (house_finsum_le ℓ _ _).trans ?_
  refine ((Finset.sum_le_sum fun μ _ => house_finsum_le ℓ _ _)).trans ?_
  unfold house_degree_weighted_sum
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
  rw [← house_degree_weighted_sum, house_monomial, map_add]
  push_cast
  rw [mul_add, Real.exp_add]
  have h := house_mul_le (p.coeff μ) (q.coeff ν)
  have h1 := (Real.exp_pos (ℓ * μ.degree)).le
  have h2 := (Real.exp_pos (ℓ * ν.degree)).le
  calc house (p.coeff μ * q.coeff ν) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree))
      ≤ house (p.coeff μ) * house (q.coeff ν) *
          (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree)) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg h1 h2)
    _ = _ := by ring

theorem gauss_norm_pow (ℓ : ℝ) (p : MvPolynomial (Fin r) F) (n : ℕ) :
    house_degree_weighted_sum ℓ (p ^ n) ≤ house_degree_weighted_sum ℓ p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, gauss_norm_C, house_one_house_function_norm_inequality]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (house_weight_mul_le_mul ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (house_nonneg_house_function_norm_inequality ℓ p))

theorem house_norm_one_le (ℓ : ℝ) : house_degree_weighted_sum ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  rw [← C_1, gauss_norm_C, h]

theorem gauss_norm_finset_prod (ℓ : ℝ) (s : Finset (Fin r)) (f : Fin r → MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house_degree_weighted_sum ℓ (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using house_norm_one_le ℓ
  · intro i s hi ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (house_weight_mul_le_mul ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg_house_function_norm_inequality ℓ _))

theorem house_norm_aeval_monomial_le (ℓ t : ℝ) (x : Fin r → MvPolynomial (Fin r) F)
    (hx : ∀ k, house_degree_weighted_sum ℓ (x k) ≤ t) (ν : Fin r →₀ ℕ) (c : F) :
    house_degree_weighted_sum ℓ (aeval x (monomial ν c)) ≤ house c * t ^ ν.degree := by
  rw [aeval_monomial, algebraMap_eq]
  refine (house_weight_mul_le_mul ℓ _ _).trans ?_
  rw [gauss_norm_C]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg c)
  rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine (gauss_norm_finset_prod ℓ _ _).trans
    (Finset.prod_le_prod₀ (fun i _ => house_nonneg_house_function_norm_inequality ℓ _) fun i _ => ?_)
  exact (gauss_norm_pow ℓ _ _).trans (pow_le_pow_left₀ (house_nonneg_house_function_norm_inequality ℓ _) (hx i) _)

theorem house_norm_pderiv_bounded_poly_le (ℓ β t : ℝ) (m : ℕ) (x : Fin r → MvPolynomial (Fin r) F)
    (H : MvPolynomial (Fin r) F) (j : Fin r) (height_of_finite_family_nonneg : 0 ≤ t) (height_eq_one_when_in_ring : t ≤ 1)
    (hx : ∀ k, house_degree_weighted_sum ℓ (x k) ≤ t) (h_coeff_vanishes_3 : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 → H.coeff μ = 0)
    (h_log_height_bound_6 : ∀ μ : Fin r →₀ ℕ, m ≤ μ.degree → H.coeff μ = 0)
    (h_continuous_on : ∀ μ, house (H.coeff μ) ≤ Real.exp β) :
    house_degree_weighted_sum ℓ (aeval x (pderiv j H)) ≤ (m : ℝ) ^ (r + 1) * Real.exp β * t := by
  classical
  have hsupp : ∀ μ ∈ H.support, 2 ≤ μ.degree ∧ μ.degree < m := by
    intro μ hμ
    rw [MvPolynomial.mem_support_iff] at hμ
    exact ⟨not_lt.mp fun h => hμ (h_coeff_vanishes_3 μ h), not_le.mp fun h => hμ (h_log_height_bound_6 μ h)⟩
  have log_height_bound_2 : ∀ μ ∈ H.support, house_degree_weighted_sum ℓ (aeval x (pderiv j (monomial μ (H.coeff μ)))) ≤
      (m : ℝ) * Real.exp β * t := by
    intro μ hμ
    obtain ⟨h2, hm⟩ := hsupp μ hμ
    rw [pderiv_monomial]
    refine (house_norm_aeval_monomial_le ℓ t x hx _ _).trans ?_
    rw [mul_comm (H.coeff μ), house_nat_mul]
    by_cases hj : μ j = 0
    · rw [hj, Nat.cast_zero, zero_mul, zero_mul]; positivity
    · have hle : Finsupp.single j 1 ≤ μ :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
      have total_coeff_degree : (μ - Finsupp.single j 1).degree + 1 = μ.degree := by
        conv_rhs => rw [← tsub_add_cancel_of_le hle]
        rw [map_add, Finsupp.degree_single]
      have house_pow_le_pow_house : t ^ (μ - Finsupp.single j 1).degree ≤ t :=
        pow_le_of_le_one height_of_finite_family_nonneg height_eq_one_when_in_ring (by omega)
      have log_height_bound_4 : (μ j : ℝ) ≤ m := by exact_mod_cast (Finsupp.le_degree j μ).trans hm.le
      exact mul_le_mul (mul_le_mul log_height_bound_4 (h_continuous_on μ) (house_nonneg _) (Nat.cast_nonneg _)) house_pow_le_pow_house
        (pow_nonneg height_of_finite_family_nonneg _) (by positivity)
  have hcard : H.support.card ≤ m ^ r := by
    calc H.support.card = (H.support.image (fun μ : Fin r →₀ ℕ => (μ : Fin r → ℕ))).card :=
          (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
      _ ≤ (Fintype.piFinset fun _ : Fin r => Finset.range m).card := by
          refine Finset.card_le_card fun f hf => ?_
          obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hf
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_range.mpr ((Finsupp.le_degree i μ).trans_lt (hsupp μ hμ).2)
      _ = m ^ r := by simp [Fintype.card_piFinset]
  calc house_degree_weighted_sum ℓ (aeval x (pderiv j H))
      = house_degree_weighted_sum ℓ (∑ μ ∈ H.support, aeval x (pderiv j (monomial μ (H.coeff μ)))) := by
        conv_lhs => rw [as_sum H]
        rw [map_sum, map_sum]
    _ ≤ ∑ μ ∈ H.support, (m : ℝ) * Real.exp β * t :=
        (house_finsum_le ℓ _ _).trans (Finset.sum_le_sum log_height_bound_2)
    _ = H.support.card * ((m : ℝ) * Real.exp β * t) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r * ((m : ℝ) * Real.exp β * t) := by
        gcongr
        exact_mod_cast hcard
    _ = (m : ℝ) ^ (r + 1) * Real.exp β * t := by ring

end Norms

section Ideals

theorem aeval_taylor_remainder_in_ideal_sq {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (p : MvPolynomial σ R) (x δ : σ → S) :
    aeval (x + δ) p - aeval x p - ∑ j, aeval x (pderiv j p) * δ j ∈
      Ideal.span (Set.range δ) ^ 2 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have h : aeval (x + δ) (p + q) - aeval x (p + q) - ∑ j, aeval x (pderiv j (p + q)) * δ j =
        (aeval (x + δ) p - aeval x p - ∑ j, aeval x (pderiv j p) * δ j) +
          (aeval (x + δ) q - aeval x q - ∑ j, aeval x (pderiv j q) * δ j) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [h]; exact Ideal.add_mem _ hp hq
  | mul_X p n hp =>
    have hs : ∑ j, aeval x (pderiv j p) * δ j ∈ Ideal.span (Set.range δ) :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hp1 : aeval (x + δ) p - aeval x p ∈ Ideal.span (Set.range δ) := by
      have := Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero hp) hs
      rwa [sub_add_cancel] at this
    have sieve_exists : ∑ j, aeval x (pderiv j (X n : MvPolynomial σ R)) * δ j = δ n := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X n)) * δ j =
        aeval x p * δ n + x n * ∑ j, aeval x (pderiv j p) * δ j := by
      rw [← sieve_exists, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      ring
    have v_le_bound_expr : aeval (x + δ) (p * X n) - aeval x (p * X n) -
        ∑ j, aeval x (pderiv j (p * X n)) * δ j =
        x n * (aeval (x + δ) p - aeval x p - ∑ j, aeval x (pderiv j p) * δ j) +
          (aeval (x + δ) p - aeval x p) * δ n := by
      rw [hsum, map_mul, map_mul, aeval_X, aeval_X, Pi.add_apply]; ring
    rw [v_le_bound_expr]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul hp1 (Ideal.subset_span ⟨n, rfl⟩)

theorem ideal_sup_sq_le {R : Type} [CommRing R] (I L : Ideal R) : (I ⊔ L) ^ 2 ≤ I ^ 2 ⊔ L := by
  rw [pow_two, pow_two, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  have h1 : I * L ≤ L := Ideal.mul_le_right
  have h2 : L * I ≤ L := Ideal.mul_le_left
  have h3 : L * L ≤ L := Ideal.mul_le_left
  exact sup_le (sup_le le_sup_left (h1.trans le_sup_right))
    (sup_le (h2.trans le_sup_right) (h3.trans le_sup_right))

theorem zero_constant_coeff_in_irrelevant_ideal {R : Type} [CommRing R] {r : ℕ}
    (p : MvPolynomial (Fin r) R) (hp : constantCoeff p = 0) :
    p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) := by
  have h : p ∈ Ideal.span ((X : Fin r → MvPolynomial (Fin r) R) '' Set.univ) := by
    rw [mem_ideal_span_X_image]
    intro μ hμ
    by_contra kernel_nonzero
    have hμ0 : μ = 0 := by
      ext i; by_contra hi; exact kernel_nonzero ⟨i, Set.mem_univ i, hi⟩
    rw [hμ0, MvPolynomial.mem_support_iff, ← constantCoeff_eq] at hμ
    exact hμ hp
  rwa [Set.image_univ] at h

theorem aeval_preserves_irrelevant_ideal {R : Type} [CommRing R] {r : ℕ}
    (x : Fin r → MvPolynomial (Fin r) R)
    (hx : ∀ k, x k ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)))
    (p : MvPolynomial (Fin r) R)
    (hp : p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R))) :
    aeval x p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) := by
  have h := Ideal.mem_map_of_mem (aeval x : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R) hp
  rw [Ideal.map_span] at h
  refine (Ideal.span_le.mpr ?_) h
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  simpa using hx k

theorem pderiv_low_degree_in_irrelevant_ideal {R : Type} [CommRing R] {r : ℕ} (H : MvPolynomial (Fin r) R)
    (h_coeff_vanishes_3 : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 → H.coeff μ = 0) (j : Fin r) :
    pderiv j H ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) := by
  refine zero_constant_coeff_in_irrelevant_ideal _ ?_
  rw [constantCoeff_eq, coeff_pderiv, h_coeff_vanishes_3 _ (by simp), zero_mul]

end Ideals

section valuation_transfer_main
variable {F : Type} [Field F] [NumberField F]

theorem house_bound_from_places (z : F) (c : ℝ)
    (h : ∀ w : InfinitePlace F, w z ≤ c) : house z ≤ c := by
  rw [house_eq_sup']
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ : F →+* ℂ => ‖φ z‖₊)
  rw [hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _

theorem house_inv_le_inv (z : F) (c : ℝ) (hc : 0 < c)
    (h : ∀ w : InfinitePlace F, c ≤ w z) : house z⁻¹ ≤ c⁻¹ := by
  refine house_bound_from_places _ _ fun w => ?_
  rw [map_inv₀]
  exact inv_anti₀ hc (h w)

theorem nonzero_if_bounded_below_at_infinite_places (z : F) (c : ℝ) (hc : 0 < c)
    (h : ∀ w : InfinitePlace F, c ≤ w z) : z ≠ 0 := by
  intro hz
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have := h w
  rw [hz, map_zero] at this
  linarith

end valuation_transfer_main

theorem exp_inequalities_from_parameter_bound (m r : ℕ) (ℓ β A : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (hℓ : 0 ≤ ℓ)
    (hβ : 0 ≤ β) (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    2 * Real.exp (ℓ - A) ≤ 1 ∧ 2 * Real.exp (ℓ - A) ≤ Real.exp ℓ ∧
      Real.exp β * (2 * Real.exp (ℓ - A)) ≤ Real.exp ℓ ∧
      (r : ℝ) * ((m : ℝ) ^ (r + 1) * Real.exp β * (2 * Real.exp (ℓ - A))) ≤ 1 / 20 ∧
      Real.exp β * Real.exp (-A) ≤ 1 / 4 ∧ 4 ≤ Real.exp A ∧ Real.exp β ≤ Real.exp A := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_m_le_n : (r : ℝ) ≤ m * r := by nlinarith
  have h12 : 12 ≤ 3 * (m : ℝ) * (r + 3) := by nlinarith
  have exp_neg_12_bound : Real.exp (-12) ≤ 1 / 13 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (12 : ℝ)])
  have h_ell_le_bound : Real.exp (ℓ - A) ≤ 1 / 13 := (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_12_bound
  have exp_shift_bound : Real.exp (ℓ - A) ≤ Real.exp ℓ * (1 / 13) := by
    calc Real.exp (ℓ - A) ≤ Real.exp (ℓ + -12) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ℓ * Real.exp (-12) := Real.exp_add _ _
      _ ≤ Real.exp ℓ * (1 / 13) := by gcongr
  have hE := Real.exp_pos ℓ
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, Real.exp_le_exp.mpr (by linarith)⟩
  · calc Real.exp β * (2 * Real.exp (ℓ - A)) = 2 * Real.exp (ℓ + (β - A)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (ℓ + -12) := by gcongr; linarith
      _ = 2 * (Real.exp ℓ * Real.exp (-12)) := by rw [Real.exp_add]
      _ ≤ 2 * (Real.exp ℓ * (1 / 13)) := by gcongr
      _ ≤ Real.exp ℓ := by linarith
  · have h_m_le_exp_l : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
    have h_exp_lower_bound_3 : (r : ℝ) ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
    have house_pow_le_pow_house : (m : ℝ) ^ (r + 1) ≤ Real.exp (((r : ℝ) + 1) * m) := by
      calc (m : ℝ) ^ (r + 1) ≤ Real.exp m ^ (r + 1) := pow_le_pow_left₀ (by positivity) h_m_le_exp_l _
        _ = Real.exp (((r : ℝ) + 1) * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h_exp_neg8 : Real.exp (-8) ≤ 1 / 81 := by
      have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have z_sub_x_ne_zero : Real.exp 8 = Real.exp 2 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have exp8_lower_bound : (81 : ℝ) ≤ Real.exp 8 := by
        rw [z_sub_x_ne_zero]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h2 4]
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) exp8_lower_bound
    calc (r : ℝ) * ((m : ℝ) ^ (r + 1) * Real.exp β * (2 * Real.exp (ℓ - A)))
        ≤ Real.exp r * (Real.exp (((r : ℝ) +   1) * m) * Real.exp β * (2 * Real.exp (ℓ - A))) := by
          gcongr
      _ = 2 * Real.exp (r + ((r : ℝ) + 1) * m  + β + (ℓ - A)) := by
          simp only [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-8) := by gcongr; nlinarith
      _ ≤ 1 / 20 := by linarith
  · rw [← Real.exp_add]
    linarith [(Real.exp_le_exp.mpr (by linarith : β + -A ≤ -12)).trans exp_neg_12_bound]
  · linarith [Real.add_one_le_exp A]

theorem basis_map_eq_lifted {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : auxiliary_data_structure_algebraic_number_theory_minkowski s m i₁ i₂ β A) (i : Fin r) :
    N.truncation_submodule i = (X i - C ((N.a i : 𝓞 F) : F) * X i₁) +
      aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) (N.h i)) := by
  rw [auxiliary_data_structure_algebraic_number_theory_minkowski.truncation_submodule, coordinate_shift_substitution, aeval_eq_bind₁, map_bind₁, ← aeval_eq_bind₁]
  simp only [map_add, map_sub, map_mul, map_X, map_C, aeval_X]

end bounded_height_framework.algebraic_number_theory_minkowski.house_function_norm_inequality
