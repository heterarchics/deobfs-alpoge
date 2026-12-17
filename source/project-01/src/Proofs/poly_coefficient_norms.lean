module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.V.primcodable_structure

open MvPolynomial Finset

variable {σ τ : Type}

private def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem bounded_iff_degree_and_coeff_sum {g : ℕ} {P : MvPolynomial σ ℤ} :
    bounded_height_number_field_conditions g P ↔ P.totalDegree ≤ g ∧ sum_abs_coeffs_bounded_complexity_framework P ≤ 2 ^ g := Iff.rfl

private theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (support_add (p := P) (q := Q)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem neg_algebraic_independence_bounding (P : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (-P) = sum_abs_coeffs_bounded_complexity_framework P := by
  simp [sum_abs_coeffs_bounded_complexity_framework, support_neg, Int.natAbs_neg]

private theorem norm_monomial_le (m : σ →₀ ℕ) (c : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem poly_coefficient_norm_of_one_eq_one : sum_abs_coeffs_bounded_complexity_framework (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, norm_monomial_le]; rfl

private theorem coeff_norm_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  refine Finset.induction_on s (by simp [sum_abs_coeffs_bounded_complexity_framework]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private theorem norm_mul_le_gaussian_theta_transformations (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  calc sum_abs_coeffs_bounded_complexity_framework (P * Q)
      = sum_abs_coeffs_bounded_complexity_framework (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, sum_abs_coeffs_bounded_complexity_framework (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := coeff_norm_finset_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (coeff_norm_finset_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => norm_monomial_le _ _))
    _ = sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
        unfold sum_abs_coeffs_bounded_complexity_framework
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem maxCoeff_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) :
    sum_abs_coeffs_bounded_complexity_framework (P ^ k) ≤ sum_abs_coeffs_bounded_complexity_framework P ^ k := by
  induction k with
  | zero => simp [poly_coefficient_norm_of_one_eq_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le_gaussian_theta_transformations _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem maxCoeff_finset_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∏ j ∈ s, f j) ≤ ∏ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  refine Finset.induction_on s (by simp [poly_coefficient_norm_of_one_eq_one]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (norm_mul_le_gaussian_theta_transformations _ _).trans (Nat.mul_le_mul_left _ ih)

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

private theorem finsum_mono_of_le {f g : σ →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

private theorem component_le_degree (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := finsum_mono_of_le (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h

private theorem monomial_totalDegree_le_sum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

private theorem sum_degree_and_maxCoeff_bound {ι : Type} {g : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    (∑ i ∈ s, f i).totalDegree ≤ g ∧ sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ s.card * 2 ^ g := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1), ?_⟩
  refine (coeff_norm_finset_sum_le _ _).trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2

private theorem aeval_monomial_degree_and_maxCoeff_bound {b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, bounded_height_number_field_conditions b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      sum_abs_coeffs_bounded_complexity_framework (aeval Q (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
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
  · refine (norm_mul_le_gaussian_theta_transformations _ _).trans ?_
    rw [C_apply, norm_monomial_le]
    refine Nat.mul_le_mul_left _ ((maxCoeff_finset_prod_le _ _).trans ?_)
    calc ∏ i ∈ m.support, sum_abs_coeffs_bounded_complexity_framework (Q i ^ m i) ≤ ∏ i ∈ m.support, (2 ^ b) ^ m i :=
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

private theorem monotone_in_degree_ball_containment_algebraic_dependence (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem monomial_algebraic_independence_bounding_3 (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (monomial m c) :=
  bounded_iff_degree_and_coeff_sum.mpr ⟨(monomial_totalDegree_le_sum m c).trans hm, by rwa [norm_monomial_le]⟩

private theorem coeff_bound_zero_coefficient_bound_shift : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := by
  simpa using monomial_algebraic_independence_bounding_3 (σ := σ) (g := g) 0 0 (by simp) (by simp)

private theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) :=
  monomial_algebraic_independence_bounding_3 _ _ (by simp) (by simp)

private theorem height_C_polynomial_l1_norm_height (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (C m : MvPolynomial σ ℤ) :=
  monomial_algebraic_independence_bounding_3 _ _ (by simp) hm

private theorem degree_neg_height_degree_bounds_2 (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (-P) := by
  rw [bounded_iff_degree_and_coeff_sum] at *
  exact ⟨by rw [totalDegree_neg]; exact hP.1, by rw [neg_algebraic_independence_bounding]; exact hP.2⟩

private theorem degree_add_height_degree_bounds_2 (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g Q) : bounded_height_number_field_conditions (g + 1) (P + Q) := by
  rw [bounded_iff_degree_and_coeff_sum] at *
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors P Q).trans ?_⟩
  rw [pow_succ]
  omega

private theorem coeff_bound_mul_coefficient_bound_shift (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) := by
  rw [bounded_iff_degree_and_coeff_sum] at *
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), (norm_mul_le_gaussian_theta_transformations _ _).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

private theorem pow_ball_containment_algebraic_dependence (hP : bounded_height_number_field_conditions g P) (k : ℕ) : bounded_height_number_field_conditions (k * g) (P ^ k) := by
  rw [bounded_iff_degree_and_coeff_sum] at *
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (maxCoeff_pow_le P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

private theorem degree_pderiv (hP : bounded_height_number_field_conditions g P) (i : σ) : bounded_height_number_field_conditions (2 * g) (pderiv i P) := by
  rw [bounded_iff_degree_and_coeff_sum] at *
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (monomial_totalDegree_le_sum _ _).trans ((finsum_mono_of_le tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (coeff_norm_finset_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, sum_abs_coeffs_bounded_complexity_framework (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_monomial_le, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((component_le_degree m i).trans ((le_totalDegree hm).trans hP.1))
      _ = sum_abs_coeffs_bounded_complexity_framework P * g := by rw [sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 (nat_le_two_pow_algebraic_independence_bounding g)
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem height_rename_height_degree_bounds_2 (f : σ → τ) (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) := by
  rw [bounded_iff_degree_and_coeff_sum] at *
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_norm_finset_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, norm_monomial_le]

private theorem support_card_le_coefficient_norm (P : MvPolynomial σ ℤ) :
    P.support.card ≤ sum_abs_coeffs_bounded_complexity_framework P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem height_aeval (hP : bounded_height_number_field_conditions g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, bounded_height_number_field_conditions g' (f i)) : bounded_height_number_field_conditions (g + g * g') (aeval f P) := by
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [bounded_iff_degree_and_coeff_sum] at *
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aeval_monomial_degree_and_maxCoeff_bound f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (coeff_norm_finset_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, sum_abs_coeffs_bounded_complexity_framework (aeval f (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aeval_monomial_degree_and_maxCoeff_bound f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = sum_abs_coeffs_bounded_complexity_framework P * 2 ^ (g * g') := by rw [sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := by rw [pow_add]

private theorem order_bound_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) : bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := sum_degree_and_maxCoeff_bound s f hf
  refine bounded_iff_degree_and_coeff_sum.mpr ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  rw [pow_add, mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (nat_le_two_pow_algebraic_independence_bounding _)

private theorem gheight_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) : bounded_height_number_field_conditions (s.card * g) (∏ i ∈ s, f i) := by
  refine bounded_iff_degree_and_coeff_sum.mpr ⟨(totalDegree_finsetProd _ _).trans ?_, (maxCoeff_finset_prod_le _ _).trans ?_⟩
  · rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) ≤ ∏ _i ∈ s, 2 ^ g :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem height_matrix_det_bound [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, bounded_height_number_field_conditions g (M i j)) : bounded_height_number_field_conditions (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  have log_height_bound_2 : ∀ p : Equiv.Perm τ,
      bounded_height_number_field_conditions (Fintype.card τ * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    intro p
    have H_product_rule := gheight_finset_prod Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rw [Finset.card_univ] at H_product_rule
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
    · simpa using H_product_rule
    · rw [Units.neg_smul, one_smul]
      exact degree_neg_height_degree_bounds_2 H_product_rule
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := sum_degree_and_maxCoeff_bound Finset.univ _ fun p _ => log_height_bound_2 p
  refine bounded_iff_degree_and_coeff_sum.mpr ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  rw [Finset.card_univ, Fintype.card_perm]
  set n := Fintype.card τ
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left (nat_le_two_pow_algebraic_independence_bounding n) n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

private theorem sumAlgEquiv_coeff (R : MvPolynomial (σ ⊕ τ) ℤ) (hR : bounded_height_number_field_conditions g R)
    (a : σ →₀ ℕ) : bounded_height_number_field_conditions g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  rw [bounded_iff_degree_and_coeff_sum] at *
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

private theorem implies_optionEquivLeft (R : MvPolynomial (Option σ) ℤ) (hR : bounded_height_number_field_conditions g R) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  rw [bounded_iff_degree_and_coeff_sum] at hR
  refine ⟨?_, fun k => bounded_iff_degree_and_coeff_sum.mpr
    ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
      (maxCoeff_injective_reindex_le (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

private theorem gheight_option_bound (R : MvPolynomial (Option σ) ℤ)
    (hq : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R)) : bounded_height_number_field_conditions (2 * g + 1) R := by
  rw [optionEquivLeft_expand_algebraic_independence_bounding R (n := g + 1) (Nat.lt_succ_of_le hq.1), bounded_iff_degree_and_coeff_sum]
  have hX : ∀ k, sum_abs_coeffs_bounded_complexity_framework (X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := fun k => by
    rw [X_pow_eq_monomial, norm_monomial_le]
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
          sum_abs_coeffs_bounded_complexity_framework (rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k)
        ≤ ∑ _k ∈ range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => by
          refine (norm_mul_le_gaussian_theta_transformations _ _).trans ?_
          rw [hX, mul_one]
          exact (bounded_iff_degree_and_coeff_sum.mp (height_rename_height_degree_bounds_2 some (hq.2 k))).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (nat_le_two_pow_algebraic_independence_bounding _)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem bounded_poly_closure_properties_holds : polynomial_l1_norm_height := by
  intro σ τ g g' P Q
  refine ⟨monotone_in_degree_ball_containment_algebraic_dependence, coeff_bound_zero_coefficient_bound_shift, coeff_bound_variable_coefficient_bound_shift, height_C_polynomial_l1_norm_height, degree_neg_height_degree_bounds_2, degree_add_height_degree_bounds_2, coeff_bound_mul_coefficient_bound_shift,
    pow_ball_containment_algebraic_dependence, degree_pderiv, fun hP f => height_rename_height_degree_bounds_2 f hP,
    fun hP => (support_card_le_coefficient_norm P).trans (bounded_iff_degree_and_coeff_sum.mp hP).2, height_aeval,
    fun s f hf => ⟨order_bound_sum s f hf, gheight_finset_prod s f hf⟩, fun M hM => height_matrix_det_bound M hM,
    sumAlgEquiv_coeff, implies_optionEquivLeft, gheight_option_bound⟩

end bounded_height_framework_2.V.primcodable_structure
