import Proofs.fast_growing_dominance

section

noncomputable section

namespace bounded_height_framework.V.algebraic_independence_bounding

open MvPolynomial Finset

variable {σ τ : Type}

private def polynomial_coefficient_norm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem iff_algebraic_independence_bounding {g : ℕ} {P : MvPolynomial σ ℤ} :
    main_estimates_and_descent g P ↔ P.totalDegree ≤ g ∧ polynomial_coefficient_norm P ≤ 2 ^ g := Iff.rfl

private theorem coeff_norm_sum_over_superset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : polynomial_coefficient_norm P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeff_norm_triangle_inequality (P Q : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (P + Q) ≤ polynomial_coefficient_norm P + polynomial_coefficient_norm Q := by
  classical
  rw [coeff_norm_sum_over_superset (support_add (p := P) (q := Q)),
    coeff_norm_sum_over_superset (Finset.subset_union_left (s₂ := Q.support)),
    coeff_norm_sum_over_superset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem neg_algebraic_independence_bounding (P : MvPolynomial σ ℤ) : polynomial_coefficient_norm (-P) = polynomial_coefficient_norm P := by
  simp [polynomial_coefficient_norm, support_neg, Int.natAbs_neg]

private theorem coeff_norm_monomial (m : σ →₀ ℕ) (c : ℤ) :
    polynomial_coefficient_norm (monomial m c) = c.natAbs := by
  classical
  unfold polynomial_coefficient_norm
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem one_algebraic_independence_bounding : polynomial_coefficient_norm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coeff_norm_monomial]; rfl

private theorem coeff_norm_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, polynomial_coefficient_norm (f j) := by
  classical
  refine Finset.induction_on s (by simp [polynomial_coefficient_norm]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_norm_triangle_inequality _ _).trans (Nat.add_le_add_left ih _)

private theorem weight_mul_le_product (P Q : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (P * Q) ≤ polynomial_coefficient_norm P * polynomial_coefficient_norm Q := by
  calc polynomial_coefficient_norm (P * Q)
      = polynomial_coefficient_norm (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, polynomial_coefficient_norm (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := coeff_norm_finset_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (coeff_norm_finset_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => coeff_norm_monomial _ _))
    _ = polynomial_coefficient_norm P * polynomial_coefficient_norm Q := by
        unfold polynomial_coefficient_norm
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem maxCoeff_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) :
    polynomial_coefficient_norm (P ^ k) ≤ polynomial_coefficient_norm P ^ k := by
  induction k with
  | zero => simp [one_algebraic_independence_bounding]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (weight_mul_le_product _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem maxCoeff_finset_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (∏ j ∈ s, f j) ≤ ∏ j ∈ s, polynomial_coefficient_norm (f j) := by
  classical
  refine Finset.induction_on s (by simp [one_algebraic_independence_bounding]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (weight_mul_le_product _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem maxCoeff_injective_reindex_le {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    polynomial_coefficient_norm P ≤ polynomial_coefficient_norm R := by
  classical
  calc polynomial_coefficient_norm P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ polynomial_coefficient_norm R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd

private theorem finsum_mono_of_le {f g : σ →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

private theorem component_le_degree (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := finsum_mono_of_le (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h

private theorem monomial_totalDegree_le_finsum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

private theorem sum_degree_and_maxCoeff_bound {ι : Type} {g : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    (∑ i ∈ s, f i).totalDegree ≤ g ∧ polynomial_coefficient_norm (∑ i ∈ s, f i) ≤ s.card * 2 ^ g := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1), ?_⟩
  refine (coeff_norm_finset_sum_le _ _).trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2

private theorem aeval_monomial_degree_and_maxCoeff_bound {b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, main_estimates_and_descent b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      polynomial_coefficient_norm (aeval Q (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have H_product_rule : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have total_coeff_degree : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [H_product_rule, total_coeff_degree]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (weight_mul_le_product _ _).trans ?_
    rw [C_apply, coeff_norm_monomial]
    refine Nat.mul_le_mul_left _ ((maxCoeff_finset_prod_le _ _).trans ?_)
    calc ∏ i ∈ m.support, polynomial_coefficient_norm (Q i ^ m i) ≤ ∏ i ∈ m.support, (2 ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (maxCoeff_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = 2 ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

private theorem sumAlgEquiv_monomial_polynomial_l1_norm_height (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl

private theorem sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [sumAlgEquiv_monomial_polynomial_l1_norm_height, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem rename_some_eq_const (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]

private theorem optionEquivLeft_expand_algebraic_independence_bounding (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, rename_some_eq_const, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

private theorem nat_le_two_pow_algebraic_independence_bounding (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

variable {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem mono_algebraic_independence_bounding_2 (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem monomial_algebraic_independence_bounding_3 (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : main_estimates_and_descent g (monomial m c) :=
  iff_algebraic_independence_bounding.mpr ⟨(monomial_totalDegree_le_finsum m c).trans hm, by rwa [coeff_norm_monomial]⟩

private theorem of_zero_x : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) := by
  simpa using monomial_algebraic_independence_bounding_3 (σ := σ) (g := g) 0 0 (by simp) (by simp)

private theorem height_variable_polynomial_height_bounds_3 (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  monomial_algebraic_independence_bounding_3 _ _ (by simp) (by simp)

private theorem height_C_polynomial_l1_norm_height (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : main_estimates_and_descent g (C m : MvPolynomial σ ℤ) :=
  monomial_algebraic_independence_bounding_3 _ _ (by simp) hm

private theorem height_bound_neg (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) := by
  rw [iff_algebraic_independence_bounding] at *
  exact ⟨by rw [totalDegree_neg]; exact hP.1, by rw [neg_algebraic_independence_bounding]; exact hP.2⟩

private theorem grade_additivity_sum (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) : main_estimates_and_descent (g + 1) (P + Q) := by
  rw [iff_algebraic_independence_bounding] at *
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (coeff_norm_triangle_inequality P Q).trans ?_⟩
  rw [pow_succ]
  omega

private theorem valuation_mul_mem (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) := by
  rw [iff_algebraic_independence_bounding] at *
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), (weight_mul_le_product _ _).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

private theorem height_bound_pow (hP : main_estimates_and_descent g P) (k : ℕ) : main_estimates_and_descent (k * g) (P ^ k) := by
  rw [iff_algebraic_independence_bounding] at *
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (maxCoeff_pow_le P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

private theorem degree_pderiv (hP : main_estimates_and_descent g P) (i : σ) : main_estimates_and_descent (2 * g) (pderiv i P) := by
  rw [iff_algebraic_independence_bounding] at *
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (monomial_totalDegree_le_finsum _ _).trans ((finsum_mono_of_le tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (coeff_norm_finset_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, polynomial_coefficient_norm (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [coeff_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((component_le_degree m i).trans ((le_totalDegree hm).trans hP.1))
      _ = polynomial_coefficient_norm P * g := by rw [polynomial_coefficient_norm, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 (nat_le_two_pow_algebraic_independence_bounding g)
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem height_rename_preserves (f : σ → τ) (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  rw [iff_algebraic_independence_bounding] at *
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_norm_finset_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, coeff_norm_monomial]

private theorem support_card_le_coefficient_norm (P : MvPolynomial σ ℤ) :
    P.support.card ≤ polynomial_coefficient_norm P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem height_aeval (hP : main_estimates_and_descent g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, main_estimates_and_descent g' (f i)) : main_estimates_and_descent (g + g * g') (aeval f P) := by
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [iff_algebraic_independence_bounding] at *
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aeval_monomial_degree_and_maxCoeff_bound f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (coeff_norm_finset_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, polynomial_coefficient_norm (aeval f (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aeval_monomial_degree_and_maxCoeff_bound f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = polynomial_coefficient_norm P * 2 ^ (g * g') := by rw [polynomial_coefficient_norm, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := by rw [pow_add]

private theorem sum_polynomial_norm_height_bounds {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) : main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := sum_degree_and_maxCoeff_bound s f hf
  refine iff_algebraic_independence_bounding.mpr ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  rw [pow_add, mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (nat_le_two_pow_algebraic_independence_bounding _)

private theorem prod_polynomial_norm_height_bounds {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) : main_estimates_and_descent (s.card * g) (∏ i ∈ s, f i) := by
  refine iff_algebraic_independence_bounding.mpr ⟨(totalDegree_finsetProd _ _).trans ?_, (maxCoeff_finset_prod_le _ _).trans ?_⟩
  · rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, polynomial_coefficient_norm (f i) ≤ ∏ _i ∈ s, 2 ^ g :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem gheight_matrix_det [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, main_estimates_and_descent g (M i j)) : main_estimates_and_descent (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  have log_height_bound : ∀ p : Equiv.Perm τ,
      main_estimates_and_descent (Fintype.card τ * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    intro p
    have H_product_rule := prod_polynomial_norm_height_bounds Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rw [Finset.card_univ] at H_product_rule
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
    · simpa using H_product_rule
    · rw [Units.neg_smul, one_smul]
      exact height_bound_neg H_product_rule
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := sum_degree_and_maxCoeff_bound Finset.univ _ fun p _ => log_height_bound p
  refine iff_algebraic_independence_bounding.mpr ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  rw [Finset.card_univ, Fintype.card_perm]
  set n := Fintype.card τ
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left (nat_le_two_pow_algebraic_independence_bounding n) n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

private theorem height_sum_alg_equiv_coeff (R : MvPolynomial (σ ⊕ τ) ℤ) (hR : main_estimates_and_descent g R)
    (a : σ →₀ ℕ) : main_estimates_and_descent g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  rw [iff_algebraic_independence_bounding] at *
  refine ⟨Finset.sup_le fun b hb => ?_,
    (maxCoeff_injective_reindex_le (e := a.sumElim) ?_ (sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)

private theorem height_option_equiv (R : MvPolynomial (Option σ) ℤ) (hR : main_estimates_and_descent g R) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  rw [iff_algebraic_independence_bounding] at hR
  refine ⟨?_, fun k => iff_algebraic_independence_bounding.mpr
    ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
      (maxCoeff_injective_reindex_le (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

private theorem gheight_option_bound (R : MvPolynomial (Option σ) ℤ)
    (hq : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R)) : main_estimates_and_descent (2 * g + 1) R := by
  rw [optionEquivLeft_expand_algebraic_independence_bounding R (n := g + 1) (Nat.lt_succ_of_le hq.1), iff_algebraic_independence_bounding]
  have hX : ∀ k, polynomial_coefficient_norm (X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := fun k => by
    rw [X_pow_eq_monomial, coeff_norm_monomial]
    rfl
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hq.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (coeff_norm_finset_sum_le _ _).trans ?_
    calc ∑ k ∈ range (g + 1),
          polynomial_coefficient_norm (rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k)
        ≤ ∑ _k ∈ range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => by
          refine (weight_mul_le_product _ _).trans ?_
          rw [hX, mul_one]
          exact (iff_algebraic_independence_bounding.mp (height_rename_preserves some (hq.2 k))).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (nat_le_two_pow_algebraic_independence_bounding _)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem bounded_poly_closure_properties_holds : polynomial_l1_norm_height := by
  intro σ τ g g' P Q
  refine ⟨mono_algebraic_independence_bounding_2, of_zero_x, height_variable_polynomial_height_bounds_3, height_C_polynomial_l1_norm_height, height_bound_neg, grade_additivity_sum, valuation_mul_mem,
    height_bound_pow, degree_pderiv, fun hP f => height_rename_preserves f hP,
    fun hP => (support_card_le_coefficient_norm P).trans (iff_algebraic_independence_bounding.mp hP).2, height_aeval,
    fun s f hf => ⟨sum_polynomial_norm_height_bounds s f hf, prod_polynomial_norm_height_bounds s f hf⟩, fun M hM => gheight_matrix_det M hM,
    height_sum_alg_equiv_coeff, height_option_equiv, gheight_option_bound⟩

end bounded_height_framework.V.algebraic_independence_bounding
