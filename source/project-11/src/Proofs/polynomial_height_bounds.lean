import Proofs.alg_indep_bounding_framework

namespace multivariate_polynomial_homogeneous.height_bound_main

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem height_sum_over_support {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private theorem poly_coeff_sum_add_leq (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [height_sum_over_support support_add,
    height_sum_over_support (Finset.subset_union_left (s₂ := Q.support)),
    height_sum_over_support (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeff_sum_neg_eq (P : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (-P) = sum_abs_coeffs_bounded_complexity_framework P := by
  simp [sum_abs_coeffs_bounded_complexity_framework]

private theorem poly_coeff_sum_monomial_leq (m : σ →₀ ℕ) (c : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  rw [sum_abs_coeffs_bounded_complexity_framework, support_monomial]
  split_ifs with h <;> simp [h]

private theorem height_one_height_bound_main_2 : sum_abs_coeffs_bounded_complexity_framework (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, poly_coeff_sum_monomial_leq, Int.natAbs_one]

private theorem coeff_norm_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) :=
  Finset.le_sum_of_subadditive sum_abs_coeffs_bounded_complexity_framework (by simp [sum_abs_coeffs_bounded_complexity_framework]) poly_coeff_sum_add_leq s f

private theorem poly_coeff_sum_mul_leq (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  calc sum_abs_coeffs_bounded_complexity_framework (P * Q)
      = sum_abs_coeffs_bounded_complexity_framework (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (coeff_norm_finset_sum_le _ _).trans <| Finset.sum_le_sum fun a _ =>
          (coeff_norm_finset_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => poly_coeff_sum_monomial_leq _ _)
    _ = sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
        simp only [sum_abs_coeffs_bounded_complexity_framework, Int.natAbs_mul, Finset.sum_mul_sum]

private theorem height_prod_le_prod_height {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∏ j ∈ s, f j) ≤ ∏ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) :=
  Finset.le_prod_of_submultiplicative sum_abs_coeffs_bounded_complexity_framework height_one_height_bound_main_2.le poly_coeff_sum_mul_leq s f

private theorem height_pow_le_pow_height_height_bound_main_2 (P : MvPolynomial σ ℤ) (k : ℕ) :
    sum_abs_coeffs_bounded_complexity_framework (P ^ k) ≤ sum_abs_coeffs_bounded_complexity_framework P ^ k := by
  simpa using height_prod_le_prod_height (Finset.range k) fun _ => P

private theorem maxCoeff_injective_reindex_le {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    sum_abs_coeffs_bounded_complexity_framework P ≤ sum_abs_coeffs_bounded_complexity_framework R := by
  classical
  calc sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ sum_abs_coeffs_bounded_complexity_framework R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd

private theorem support_card_le_coefficient_norm (P : MvPolynomial σ ℤ) :
    P.support.card ≤ sum_abs_coeffs_bounded_complexity_framework P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem aeval_monomial_totalDegree_height_bound {b : ℕ} (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, main_estimates_and_descent b (f i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval f (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      sum_abs_coeffs_bounded_complexity_framework (aeval f (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  have total_coeff_degree : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, total_coeff_degree, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hf i).1)
  · refine (poly_coeff_sum_mul_leq _ _).trans ?_
    rw [C_apply, poly_coeff_sum_monomial_leq, ← Finset.prod_pow_eq_pow_sum]
    refine Nat.mul_le_mul_left _ ((height_prod_le_prod_height _ _).trans ?_)
    refine Finset.prod_le_prod fun i _ => (height_pow_le_pow_height_height_bound_main_2 _ _).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hf i).2 _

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

private theorem polynomial_expansion_in_option_variable (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ Finset.range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, rename_some_eq_const, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.mono (hP : main_estimates_and_descent g P) (h : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.bounded_coeff_monomial (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : main_estimates_and_descent g (MvPolynomial.monomial m c) :=
  ⟨(totalDegree_monomial_le m c).trans hm, (poly_coeff_sum_monomial_leq m c).trans_le hc⟩

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.zero_2 (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) := by
  simp [main_estimates_and_descent]

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.one_2 (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, height_one_height_bound_main_2.trans_le Nat.one_le_two_pow⟩

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.X (i : σ) : main_estimates_and_descent 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  main_estimates_and_descent.bounded_coeff_monomial _ _ (by simp) (by simp)

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.C {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    main_estimates_and_descent g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  main_estimates_and_descent.bounded_coeff_monomial _ _ (by simp) hm

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.tag_negate (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) :=
  ⟨(totalDegree_neg P).trans_le hP.1, (coeff_sum_neg_eq P).trans_le hP.2⟩

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.add (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (poly_coeff_sum_add_leq P Q).trans ?_⟩
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  unfold sum_abs_coeffs_bounded_complexity_framework
  omega

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.mul (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) :
    main_estimates_and_descent (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (poly_coeff_sum_mul_leq _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.pow (hP : main_estimates_and_descent g P) (k : ℕ) : main_estimates_and_descent (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (height_pow_le_pow_height_height_bound_main_2 P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.bounded_coeff_pderiv (hP : main_estimates_and_descent g P) (i : σ) :
    main_estimates_and_descent (2 * g) (MvPolynomial.pderiv i P) := by
  have hsum : MvPolynomial.pderiv i P =
      ∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (coeff_norm_finset_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support,
          sum_abs_coeffs_bounded_complexity_framework (MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := Finset.sum_le_sum fun m hm => by
          rw [poly_coeff_sum_monomial_leq, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _
            ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hP.1))
      _ = sum_abs_coeffs_bounded_complexity_framework P * g := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.rename (f : σ → τ) (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g (MvPolynomial.rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_norm_finset_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [rename_monomial, poly_coeff_sum_monomial_leq]

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.support_card_le_pow_height (hP : main_estimates_and_descent g P) : P.support.card ≤ 2 ^ g :=
  (support_card_le_coefficient_norm P).trans hP.2

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.aeval (hP : main_estimates_and_descent g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, main_estimates_and_descent g' (f i)) : main_estimates_and_descent (g + g * g') (MvPolynomial.aeval f P) := by
  have hsum : MvPolynomial.aeval f P =
      ∑ m ∈ P.support, MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aeval_monomial_totalDegree_height_bound f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (coeff_norm_finset_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, sum_abs_coeffs_bounded_complexity_framework (MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aeval_monomial_totalDegree_height_bound f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = sum_abs_coeffs_bounded_complexity_framework P * 2 ^ (g * g') := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ (g + g * g') := (Nat.mul_le_mul_right _ hP.2).trans_eq (pow_add _ _ _).symm

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.finsum_x {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) : main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (coeff_norm_finset_sum_le _ _).trans ?_⟩
  calc ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) ≤ s.card * 2 ^ g := Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        (hf i hi).2
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.finset_prod_x {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) : main_estimates_and_descent (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (height_prod_le_prod_height _ _).trans ?_⟩
  · exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.det [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, main_estimates_and_descent g (M i j)) :
    main_estimates_and_descent (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have log_height_bound (p : Equiv.Perm τ) : main_estimates_and_descent (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    have H_product_rule := main_estimates_and_descent.finset_prod_x Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simpa [h] using H_product_rule
    · simpa [h] using H_product_rule.tag_negate
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ =>
    (log_height_bound p).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))),
    (coeff_norm_finset_sum_le _ _).trans ?_⟩
  calc ∑ p : Equiv.Perm τ, sum_abs_coeffs_bounded_complexity_framework (Equiv.Perm.sign p • ∏ i, M (p i) i)
      ≤ n.factorial * 2 ^ (n * g) :=
        (Finset.sum_le_card_nsmul _ _ _ fun p _ => (log_height_bound p).2).trans_eq
          (by rw [Finset.card_univ, Fintype.card_perm, smul_eq_mul])
    _ ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.sum_alg_equiv_coeff_height (R : MvPolynomial (σ ⊕ τ) ℤ)
    (hR : main_estimates_and_descent g R) (a : σ →₀ ℕ) : main_estimates_and_descent g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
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

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.option_equiv_left_height (R : MvPolynomial (Option σ) ℤ)
    (hR : main_estimates_and_descent g R) : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  refine ⟨?_, fun k => ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
    (maxCoeff_injective_reindex_le (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent.option_equiv_left_height_converse (R : MvPolynomial (Option σ) ℤ)
    (hR : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R)) : main_estimates_and_descent (2 * g + 1) R := by
  rw [polynomial_expansion_in_option_variable R (n := g + 1) (Nat.lt_succ_of_le hR.1)]
  have hX (k : ℕ) : sum_abs_coeffs_bounded_complexity_framework (MvPolynomial.X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := by
    rw [X_pow_eq_monomial, poly_coeff_sum_monomial_leq, Int.natAbs_one]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hR.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (coeff_norm_finset_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (g + 1), sum_abs_coeffs_bounded_complexity_framework
          (MvPolynomial.rename some ((optionEquivLeft ℤ σ R).coeff k) * MvPolynomial.X none ^ k)
        ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ =>
          (poly_coeff_sum_mul_leq _ _).trans (by rw [hX, mul_one]; exact ((hR.2 k).rename some).2)
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem bounded_poly_closure_main_result : polynomial_l1_norm_height := fun _ _ _ _ _ _ =>
  ⟨fun h hP => hP.mono h, .zero_2 _, .X, fun _ => .C, .tag_negate, .add, .mul, .pow, .bounded_coeff_pderiv,
    fun hP f => hP.rename f, main_estimates_and_descent.support_card_le_pow_height, main_estimates_and_descent.aeval,
    fun s f hf => ⟨.finsum_x s f hf, .finset_prod_x s f hf⟩, fun M hM => .det M hM,
    main_estimates_and_descent.sum_alg_equiv_coeff_height, main_estimates_and_descent.option_equiv_left_height,
    main_estimates_and_descent.option_equiv_left_height_converse⟩

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_univariate_poly_of_mv.mono {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv g q) (h : g ≤ g') : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => (hq.2 k).mono h⟩

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence.mono {F : Type} [CommRing F] {t : σ → F} {e e' : ℕ}
    (ht : bounded_algebraic_dependence e t) (h : e ≤ e') : bounded_algebraic_dependence e' t :=
  let ⟨H, hH, hb, hz⟩ := ht; ⟨H, hH, hb.mono h, hz⟩

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant.mono {K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : bounded_dependence_with_constant g y x) (h : g ≤ g') : bounded_dependence_with_constant g' y x :=
  bounded_algebraic_dependence.mono hx h

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression.mono {K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : bounded_rational_expression g w x) (h : g ≤ g') : bounded_rational_expression g' w x :=
  let ⟨a, b, ha, hb, kernel_nonzero, he⟩ := hx; ⟨a, b, ha.mono h, hb.mono h, kernel_nonzero, he⟩

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.alg_indep_data_algebraic_independence_bounding.good_tuple_structure_truncated_gauge_approximation.mono (E : alg_indep_data_algebraic_independence_bounding) {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.good_tuple_structure_truncated_gauge_approximation g w) (h : g ≤ g') : E.good_tuple_structure_truncated_gauge_approximation g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => (hw.2.2 l).mono h⟩

end multivariate_polynomial_homogeneous.height_bound_main
