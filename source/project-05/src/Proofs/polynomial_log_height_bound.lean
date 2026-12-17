module
public import Proofs.bigraded_polynomial_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bigraded_wronskian_height
open MvPolynomial NumberField Module Height

variable {F τ : Type} [Field F] [NumberField F] {s : ℝ} {C C' : ℕ} {p q : MvPolynomial τ F}

theorem multivariate_polynomial_nonneg (p : MvPolynomial τ F) : 0 ≤ polynomial_log_height p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

private theorem weight_decomposition_as_sum (p : MvPolynomial τ F) {S : Finset (τ →₀ ℕ)} (h : p.support ⊆ S) :
    polynomial_log_height p = ∑ α ∈ S, logHeight₁ (p.coeff α) :=
  Finset.sum_subset h fun α _ hα => by rw [notMem_support_iff.mp hα, logHeight₁_zero]

private theorem partial_sum_le_log_height (p : MvPolynomial τ F) (S : Finset (τ →₀ ℕ)) :
    ∑ α ∈ S, logHeight₁ (p.coeff α) ≤ polynomial_log_height p := by
  classical
  rw [weight_decomposition_as_sum p (Finset.subset_union_right (s₁ := S))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => zero_le_logHeight₁ _

private theorem logHeight1_nat_le (n : ℕ) : logHeight₁ (n : F) ≤ finrank ℚ F * Real.log n := by
  have h := logHeight₁_sum_le (K := F) (Finset.range n) fun _ => (1 : F)
  simpa [totalWeight_eq_finrank] using h

private theorem log_le_linear_bigraded_wronskian_height (n : ℕ) : Real.log n ≤ n :=
  Real.log_le_self (Nat.cast_nonneg n)

private theorem monomial_log_height_bound_bigraded_wronskian_height (a : τ →₀ ℕ) (c : F) : polynomial_log_height (monomial a c) ≤ logHeight₁ c :=
  (weight_decomposition_as_sum _ support_monomial_subset).le.trans
    (by classical simp [coeff_monomial])

private theorem sum_monomial_log_height_bound {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ F) :
    polynomial_log_height (∑ j ∈ t, f j) ≤
      (∑ j ∈ t, ((f j).support.card : ℝ)) * (finrank ℚ F * Real.log t.card) + ∑ j ∈ t, polynomial_log_height (f j) := by
  classical
  have hcard : ((∑ j ∈ t, f j).support.card : ℝ) ≤ ∑ j ∈ t, ((f j).support.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card support_sum).trans Finset.card_biUnion_le
  have hw : 0 ≤ (finrank ℚ F : ℝ) * Real.log t.card := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  calc polynomial_log_height (∑ j ∈ t, f j)
        = ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ (∑ j ∈ t, (f j).coeff α) := by
          simp only [polynomial_log_height, coeff_sum]
    _ ≤ ∑ α ∈ (∑ j ∈ t, f j).support,
          ((finrank ℚ F : ℝ) * Real.log t.card + ∑ j ∈ t, logHeight₁ ((f j).coeff α)) :=
        Finset.sum_le_sum fun α _ => by
          simpa [totalWeight_eq_finrank] using logHeight₁_sum_le t fun j => (f j).coeff α
    _ = ((∑ j ∈ t, f j).support.card : ℝ) * (finrank ℚ F * Real.log t.card) +
          ∑ j ∈ t, ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ ((f j).coeff α) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcard hw)
          (Finset.sum_le_sum fun j _ => partial_sum_le_log_height _ _)

omit [NumberField F] in
private theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds [Fintype τ] {D : ℕ} (hD : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ Fintype.card τ := by
  classical
  have hsub : p.support.image (fun α : τ →₀ ℕ => (α : τ → ℕ)) ⊆
      Fintype.piFinset fun _ => Finset.range (D + 1) := by
    intro f hf
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hf
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans hD)
  calc p.support.card = (p.support.image fun α : τ →₀ ℕ => (α : τ → ℕ)).card :=
        (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ = (D + 1) ^ Fintype.card τ := by simp [Fintype.card_piFinset]

theorem bounded_complexity_bigraded_wronskian_height.mono (h : bounded_complexity_bigraded_wronskian_height C s p) (hC : C ≤ C') (hs : 0 ≤ s) : bounded_complexity_bigraded_wronskian_height C' s p :=
  ⟨h.1.trans hC, h.2.1.trans hC, h.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hs)⟩

theorem degree_height_bound [Fintype τ] {D H : ℕ} (hD : p.totalDegree ≤ D) (hH : polynomial_log_height p ≤ H * s) (hs : 0 ≤ s) :
    bounded_complexity_bigraded_wronskian_height (D + H + (D + 1) ^ Fintype.card τ) s p := by
  have hc := mv_poly_support_card_bound_height_and_support_cardinality_bounds hD
  refine ⟨by omega, by omega, hH.trans (mul_le_mul_of_nonneg_right ?_ hs)⟩
  exact_mod_cast (by omega : H ≤ D + H + (D + 1) ^ Fintype.card τ)

private theorem product_bound_bigraded_wronskian_height [DecidableEq τ] (hs : (finrank ℚ F : ℝ) ≤ s) (hp : bounded_complexity_bigraded_wronskian_height C s p) (hq : bounded_complexity_bigraded_wronskian_height C' s q)
    {r : MvPolynomial τ F} (total_coeff_degree : r.totalDegree ≤ max p.totalDegree q.totalDegree)
    (hsupp : r.support ⊆ p.support ∪ q.support)
    (h : ∀ α, logHeight₁ (r.coeff α) ≤
      finrank ℚ F * Real.log 2 + logHeight₁ (p.coeff α) + logHeight₁ (q.coeff α)) :
    bounded_complexity_bigraded_wronskian_height (2 * (C + C')) s r := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := hq
  have hcard : r.support.card ≤ C + C' :=
    (Finset.card_le_card hsupp).trans ((Finset.card_union_le _ _).trans (add_le_add hp2 norm_inv_two_rat_le_one))
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hl : (finrank ℚ F : ℝ) * Real.log 2 ≤ s :=
    (mul_le_of_le_one_right hw0 (Real.log_two_lt_d9.le.trans (by norm_num))).trans hs
  have hc : (r.support.card : ℝ) ≤ C + C' := by exact_mod_cast hcard
  refine ⟨total_coeff_degree.trans (max_le (by omega) (by omega)), by omega, ?_⟩
  have hsum : polynomial_log_height r ≤ r.support.card * (finrank ℚ F * Real.log 2) + polynomial_log_height p + polynomial_log_height q := by
    calc polynomial_log_height r
          ≤ ∑ α ∈ r.support, ((finrank ℚ F : ℝ) * Real.log 2 + logHeight₁ (p.coeff α) + logHeight₁ (q.coeff α)) :=
          Finset.sum_le_sum fun α _ => h α
      _ = r.support.card * (finrank ℚ F * Real.log 2) + ∑ α ∈ r.support, logHeight₁ (p.coeff α) +
            ∑ α ∈ r.support, logHeight₁ (q.coeff α) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (add_le_add le_rfl (partial_sum_le_log_height _ _)) (partial_sum_le_log_height _ _)
  have hm : (r.support.card : ℝ) * (finrank ℚ F * Real.log 2) ≤ (C + C') * s :=
    mul_le_mul hc hl (mul_nonneg hw0 (Real.log_nonneg (by norm_num))) (by positivity)
  push_cast
  linarith

theorem bounded_complexity_bigraded_wronskian_height.add (hs : (finrank ℚ F : ℝ) ≤ s) (hp : bounded_complexity_bigraded_wronskian_height C s p) (hq : bounded_complexity_bigraded_wronskian_height C' s q) :
    bounded_complexity_bigraded_wronskian_height (2 * (C + C')) s (p + q) := by
  classical
  refine product_bound_bigraded_wronskian_height hs hp hq (totalDegree_add p q) support_add fun α => ?_
  simpa [totalWeight_eq_finrank] using logHeight₁_add_le (p.coeff α) (q.coeff α)

theorem bounded_complexity_bigraded_wronskian_height.sub_2 (hs : (finrank ℚ F : ℝ) ≤ s) (hp : bounded_complexity_bigraded_wronskian_height C s p) (hq : bounded_complexity_bigraded_wronskian_height C' s q) :
    bounded_complexity_bigraded_wronskian_height (2 * (C + C')) s (p - q) := by
  classical
  refine product_bound_bigraded_wronskian_height hs hp hq (totalDegree_sub p q) (support_sub _ p q) fun α => ?_
  simpa [totalWeight_eq_finrank] using logHeight₁_sub_le (p.coeff α) (q.coeff α)

omit [NumberField F] in
private theorem mv_polynomial_mul_expansion (p q : MvPolynomial τ F) :
    p * q = ∑ x ∈ p.support ×ˢ q.support, monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2) := by
  conv_lhs => rw [p.as_sum, q.as_sum]
  rw [Finset.sum_mul_sum, Finset.sum_product]
  simp only [monomial_mul_monomial]

theorem bounded_complexity_bigraded_wronskian_height.mul (hs : (finrank ℚ F : ℝ) ≤ s) (hp : bounded_complexity_bigraded_wronskian_height C s p) (hq : bounded_complexity_bigraded_wronskian_height C' s q) :
    bounded_complexity_bigraded_wronskian_height ((C + C' + 1) ^ 4) s (p * q) := by
  classical
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := hq
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  set t := p.support ×ˢ q.support with h_t_def
  have ht : t.card ≤ C * C' := by rw [Finset.card_product]; exact Nat.mul_le_mul hp2 norm_inv_two_rat_le_one
  have house_one_le_one_house_function_and_theta_polynomials : ∀ x : (τ →₀ ℕ) × (τ →₀ ℕ),
      (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card ≤ 1 := fun x =>
    (Finset.card_le_card support_monomial_subset).trans (by simp)
  have hcs : ∑ x ∈ t, (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card ≤ t.card :=
    (Finset.sum_le_sum fun x _ => house_one_le_one_house_function_and_theta_polynomials x).trans (by simp)
  have hcard : (p * q).support.card ≤ C * C' := by
    rw [mv_polynomial_mul_expansion]
    exact ((Finset.card_le_card support_sum).trans Finset.card_biUnion_le).trans (hcs.trans ht)
  have hN : (t.card : ℝ) ≤ C * C' := by exact_mod_cast ht
  have monomial_support_bound_2 : ∑ x ∈ t, ((monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card : ℝ) ≤ t.card := by
    exact_mod_cast hcs
  have h_lift_preserves_pair : ∑ x ∈ t, polynomial_log_height (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)) ≤
      q.support.card * polynomial_log_height p + p.support.card * polynomial_log_height q := by
    calc ∑ x ∈ t, polynomial_log_height (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2))
          ≤ ∑ x ∈ t, (logHeight₁ (p.coeff x.1) + logHeight₁ (q.coeff x.2)) :=
          Finset.sum_le_sum fun x _ => (monomial_log_height_bound_bigraded_wronskian_height _ _).trans (logHeight₁_mul_le _ _)
      _ = q.support.card * polynomial_log_height p + p.support.card * polynomial_log_height q := by
          rw [h_t_def, Finset.sum_product, polynomial_log_height, polynomial_log_height, Finset.mul_sum, Finset.mul_sum]
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp [Finset.mul_sum]
  have nonvanishing_log_representation : (finrank ℚ F : ℝ) * Real.log t.card ≤ s * (C * C') :=
    mul_le_mul hs ((log_le_linear_bigraded_wronskian_height _).trans hN) (Real.log_natCast_nonneg _) hs0
  have hH : polynomial_log_height (p * q) ≤ ((C * C') ^ 2 + 2 * (C * C') : ℕ) * s := by
    have h1 := sum_monomial_log_height_bound t fun x => monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)
    rw [← mv_polynomial_mul_expansion] at h1
    have h2 : (∑ x ∈ t, ((monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card : ℝ)) *
        (finrank ℚ F * Real.log t.card) ≤ (C * C') * (s * (C * C')) :=
      mul_le_mul (monomial_support_bound_2.trans hN) nonvanishing_log_representation (mul_nonneg hw0 (Real.log_natCast_nonneg _)) (by positivity)
    have hp' : (q.support.card : ℝ) * polynomial_log_height p ≤ C' * (C * s) :=
      mul_le_mul (by exact_mod_cast norm_inv_two_rat_le_one) hp3 (multivariate_polynomial_nonneg p) (by positivity)
    have hq' : (p.support.card : ℝ) * polynomial_log_height q ≤ C * (C' * s) :=
      mul_le_mul (by exact_mod_cast hp2) hq3 (multivariate_polynomial_nonneg q) (by positivity)
    push_cast
    nlinarith
  have logHeight_nat_bound : (C * C') ^ 2 + 2 * (C * C') ≤ (C + C' + 1) ^ 4 := by
    have h1 : C * C' + 1 ≤ (C + C' + 1) ^ 2 := by nlinarith
    calc (C * C') ^ 2 + 2 * (C * C') ≤ (C * C' + 1) ^ 2 := by nlinarith
      _ ≤ ((C + C' + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (C + C' + 1) ^ 4 := by ring
  have homogeneous_component_id : C + C' + 1 ≤ (C + C' + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  refine ⟨(totalDegree_mul p q).trans (by omega), hcard.trans (by nlinarith), hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast logHeight_nat_bound) hs0

theorem bounded_complexity_bigraded_wronskian_height.finsum_x {ι : Type} (hs : (finrank ℚ F : ℝ) ≤ s) (t : Finset ι) {f : ι → MvPolynomial τ F}
    (h : ∀ j ∈ t, bounded_complexity_bigraded_wronskian_height C s (f j)) : bounded_complexity_bigraded_wronskian_height (2 * (t.card + 1) ^ 2 * C) s (∑ j ∈ t, f j) := by
  classical
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  have total_coeff_degree : (∑ j ∈ t, f j).totalDegree ≤ C :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => (h j hj).1)
  have hcs : ∑ j ∈ t, (f j).support.card ≤ t.card * C :=
    (Finset.sum_le_sum fun j hj => (h j hj).2.1).trans (by simp)
  have hcard : (∑ j ∈ t, f j).support.card ≤ t.card * C :=
    (Finset.card_le_card support_sum).trans (Finset.card_biUnion_le.trans hcs)
  have monomial_support_bound_2 : ∑ j ∈ t, ((f j).support.card : ℝ) ≤ t.card * C := by exact_mod_cast hcs
  have hH : ∑ j ∈ t, polynomial_log_height (f j) ≤ t.card * (C * s) :=
    (Finset.sum_le_sum fun j hj => (h j hj).2.2).trans (by simp)
  have nonvanishing_log_representation : (finrank ℚ F : ℝ) * Real.log t.card ≤ s * t.card :=
    mul_le_mul hs (log_le_linear_bigraded_wronskian_height _) (Real.log_natCast_nonneg _) hs0
  have h2 : (∑ j ∈ t, ((f j).support.card : ℝ)) * (finrank ℚ F * Real.log t.card) ≤ (t.card * C) * (s * t.card) :=
    mul_le_mul monomial_support_bound_2 nonvanishing_log_representation (mul_nonneg hw0 (Real.log_natCast_nonneg _)) (by positivity)
  have hsq : t.card ≤ 2 * (t.card + 1) ^ 2 := by nlinarith
  refine ⟨total_coeff_degree.trans (Nat.le_mul_of_pos_left _ (by positivity)), hcard.trans ?_, ?_⟩
  · exact Nat.mul_le_mul_right _ hsq
  · have h1 := sum_monomial_log_height_bound t f
    have hn : ((t.card : ℝ) ^ 2 + t.card) * C ≤ (2 * ((t.card : ℝ) + 1) ^ 2) * C :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    push_cast
    nlinarith

theorem bounded_complexity_bigraded_wronskian_height.bounded_X_pow_mul (h : bounded_complexity_bigraded_wronskian_height C s p) (b : τ) (N : ℕ) (hs : 0 ≤ s) : bounded_complexity_bigraded_wronskian_height (C + N) s (X b ^ N * p) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  set e : τ →₀ ℕ := Finsupp.single b N
  have hX : (X b ^ N : MvPolynomial τ F) = monomial e 1 := X_pow_eq_monomial
  have hcoeff : ∀ α, (X b ^ N * p).coeff (α + e) = p.coeff α := fun α => by
    rw [hX, coeff_monomial_mul']
    simp
  have hsupp : (X b ^ N * p).support ⊆ p.support.image (· + e) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hX, coeff_monomial_mul'] at hm
    split_ifs at hm with hle
    · refine Finset.mem_image.mpr ⟨m - e, MvPolynomial.mem_support_iff.mpr (by simpa using hm), tsub_add_cancel_of_le hle⟩
    · exact absurd rfl hm
  have hinj : Set.InjOn (· + e) (p.support : Set (τ →₀ ℕ)) := fun _ _ _ _ h => add_right_cancel h
  have hH : polynomial_log_height (X b ^ N * p) = polynomial_log_height p := by
    rw [weight_decomposition_as_sum _ hsupp, Finset.sum_image fun x hx y hy h => hinj hx hy h]
    simp only [hcoeff, polynomial_log_height]
  refine ⟨(totalDegree_mul _ _).trans ?_, (Finset.card_le_card hsupp).trans (Finset.card_image_le.trans (by omega)),
    hH ▸ h3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right C N) hs)⟩
  have := totalDegree_X_pow (R := F) b N
  omega

theorem bounded_complexity_bigraded_wronskian_height.bounded_pderiv (hs : (finrank ℚ F : ℝ) ≤ s) (h : bounded_complexity_bigraded_wronskian_height C s p) (i : τ) :
    bounded_complexity_bigraded_wronskian_height ((C + 1) ^ 2) s (pderiv i p) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  set e : τ →₀ ℕ := Finsupp.single i 1 with he
  set S := (MvPolynomial.pderiv i p).support with hS
  have hmem : ∀ m ∈ S, m + e ∈ p.support := fun m hm => by
    rw [hS, MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hinj : Set.InjOn (· + e) (S : Set (τ →₀ ℕ)) := fun _ _ _ _ h => add_right_cancel h
  have himage : S.image (· + e) ⊆ p.support := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    exact hmem m hm
  have hcard : S.card ≤ C :=
    ((Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card himage)).trans h2
  have m_le_nat_degree : ∀ m ∈ S, m.degree + 1 ≤ C := fun m hm => by
    have hle : (m + e).degree ≤ C := (le_totalDegree (hmem m hm)).trans h1
    rwa [map_add, he, Finsupp.degree_single] at hle
  have log_height_bound : ∀ m ∈ S, logHeight₁ ((MvPolynomial.pderiv i p).coeff m) ≤
      logHeight₁ (p.coeff (m + e)) + finrank ℚ F * C := fun m hm => by
    rw [coeff_pderiv]
    refine (logHeight₁_mul_le _ _).trans (add_le_add le_rfl ?_)
    have hmi : m i + 1 ≤ C := (Nat.add_le_add_right (Finsupp.le_degree i m) 1).trans (m_le_nat_degree m hm)
    have logHeight_nat_bound : logHeight₁ ((m i : F) + 1) ≤ finrank ℚ F * Real.log ((m i + 1 : ℕ) : ℝ) := by
      simpa using logHeight1_nat_le (F := F) (m i + 1)
    refine logHeight_nat_bound.trans (mul_le_mul_of_nonneg_left ((log_le_linear_bigraded_wronskian_height _).trans ?_) hw0)
    exact_mod_cast hmi
  have hshift : ∑ m ∈ S, logHeight₁ (p.coeff (m + e)) ≤ polynomial_log_height p := by
    rw [← Finset.sum_image (f := fun β => logHeight₁ (p.coeff β)) fun x hx y hy h => hinj hx hy h]
    exact partial_sum_le_log_height _ _
  have hH : polynomial_log_height (MvPolynomial.pderiv i p) ≤ C * s + S.card * (finrank ℚ F * C) := by
    calc polynomial_log_height (MvPolynomial.pderiv i p)
          ≤ ∑ m ∈ S, (logHeight₁ (p.coeff (m + e)) + finrank ℚ F * C) := Finset.sum_le_sum log_height_bound
      _ = ∑ m ∈ S, logHeight₁ (p.coeff (m + e)) + S.card * (finrank ℚ F * C) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (hshift.trans h3) le_rfl
  have hm : (S.card : ℝ) * (finrank ℚ F * C) ≤ C * (s * C) :=
    mul_le_mul (by exact_mod_cast hcard) (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
      (by positivity) (Nat.cast_nonneg _)
  refine ⟨?_, hcard.trans (by nlinarith), hH.trans ?_⟩
  · unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    have := m_le_nat_degree m hm
    change m.degree ≤ (C + 1) ^ 2
    nlinarith
  · push_cast
    nlinarith

omit [NumberField F] in
private theorem support_expansion_bigraded_wronskian_height {r : ℕ} (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) :
    const_map_witt_vector_valuation_filtration_2 p = ∑ α ∈ p.support, monomial (Finsupp.mapDomain (Sum.elim id id) α) (p.coeff α) := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F →ₐ[F] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  conv_lhs => rw [const_map_witt_vector_valuation_filtration_2, hh, p.as_sum]
  rw [map_sum]
  simp only [rename_monomial]

theorem bounded_complexity_bigraded_wronskian_height.const_map_witt_vector_valuation_filtration_2 {r : ℕ} (hs : (finrank ℚ F : ℝ) ≤ s) {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F}
    (h : bounded_complexity_bigraded_wronskian_height C s p) : bounded_complexity_bigraded_wronskian_height ((C + 1) ^ 2) s (const_map_witt_vector_valuation_filtration_2 p) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  set f : (Fin (r + 1) ⊕ Fin (r + 1) →₀ ℕ) → MvPolynomial (Fin (r + 1)) F :=
    fun α => monomial (Finsupp.mapDomain (Sum.elim id id) α) (p.coeff α) with hf
  have hcs : ∑ α ∈ p.support, (f α).support.card ≤ p.support.card :=
    (Finset.sum_le_sum (g := fun _ => 1) fun α _ =>
      (Finset.card_le_card support_monomial_subset).trans (by simp)).trans (by simp)
  have hcard : (bigraded_wronskian_height.const_map_witt_vector_valuation_filtration_2 p).support.card ≤ C := by
    rw [support_expansion_bigraded_wronskian_height]
    exact ((Finset.card_le_card support_sum).trans Finset.card_biUnion_le).trans (hcs.trans h2)
  have hsum := sum_monomial_log_height_bound p.support f
  rw [hf, ← support_expansion_bigraded_wronskian_height, ← hf] at hsum
  have h_nat_degree_bound : ∑ α ∈ p.support, polynomial_log_height (f α) ≤ polynomial_log_height p :=
    Finset.sum_le_sum fun α _ => monomial_log_height_bound_bigraded_wronskian_height _ _
  have monomial_support_bound_2 : ∑ α ∈ p.support, ((f α).support.card : ℝ) ≤ C := by exact_mod_cast hcs.trans h2
  have nonvanishing_log_representation : (finrank ℚ F : ℝ) * Real.log p.support.card ≤ s * C :=
    mul_le_mul hs ((log_le_linear_bigraded_wronskian_height _).trans (by exact_mod_cast h2)) (Real.log_natCast_nonneg _) hs0
  have hm : (∑ α ∈ p.support, ((f α).support.card : ℝ)) * (finrank ℚ F * Real.log p.support.card) ≤
      C * (s * C) :=
    mul_le_mul monomial_support_bound_2 nonvanishing_log_representation (mul_nonneg hw0 (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨(diagonal_substitution_degree_bound p).trans (h1.trans (by nlinarith)), hcard.trans (by nlinarith), ?_⟩
  push_cast
  nlinarith

theorem bounded_complexity_bigraded_wronskian_height.bi_weighted_component {r : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F} (h : bounded_complexity_bigraded_wronskian_height C s p)
    (d e : ℕ) : bounded_complexity_bigraded_wronskian_height C s (bi_weighted_component d e p) := by
  have hsub := support_subset_of_bidegree_component d e p
  refine ⟨(totalDegree_le_of_support_subset hsub).trans h.1, (Finset.card_le_card hsub).trans h.2.1, le_trans ?_ h.2.2⟩
  calc polynomial_log_height (bigraded_wronskian_height.bi_weighted_component d e p)
        = ∑ α ∈ (bigraded_wronskian_height.bi_weighted_component d e p).support, logHeight₁ (p.coeff α) :=
        Finset.sum_congr rfl fun α hα => by rw [coeff_eq_on_component_support hα]
    _ ≤ polynomial_log_height p := partial_sum_le_log_height _ _

end valuation_height_bounds_4.derivation_height_main.bigraded_wronskian_height
