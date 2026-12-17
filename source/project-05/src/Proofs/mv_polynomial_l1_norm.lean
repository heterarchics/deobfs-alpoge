module
public import Proofs.algebraic_height_bounds_setup

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial

namespace l1_norm_and_coefficient_bounds

variable {σ : Type}

theorem mv_polynomial_l1_norm_support_subset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem mv_polynomial_l1_norm_zero : mv_polynomial_l1_norm_polynomial_l1_norm_height (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mv_polynomial_l1_norm_polynomial_l1_norm_height]

theorem mv_polynomial_l1_norm_neg (P : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (-P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, support_neg, Int.natAbs_neg]

theorem mv_polynomial_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P + Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P + mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  classical
  rw [mv_polynomial_l1_norm_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    mv_polynomial_l1_norm_support_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    mv_polynomial_l1_norm_support_subset Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem mv_polynomial_l1_norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mv_polynomial_l1_norm_polynomial_l1_norm_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mv_polynomial_l1_norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mv_polynomial_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem mv_polynomial_l1_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mv_polynomial_l1_norm_zero]
  · simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, support_monomial, hc]

theorem mv_polynomial_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P * Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P * mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_mul]

theorem max_coeff_one_polynomial_l1_norm_height : mv_polynomial_l1_norm_polynomial_l1_norm_height (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', mv_polynomial_l1_norm_monomial]
  rfl

theorem max_coeff_prod_le_prod_polynomial_l1_norm_height {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mv_polynomial_l1_norm_polynomial_l1_norm_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [max_coeff_one_polynomial_l1_norm_height]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem max_coeff_pow_le_pow_polynomial_l1_norm_height (P : MvPolynomial σ ℤ) (n : ℕ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P ^ n) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P ^ n := by
  simpa using max_coeff_prod_le_prod_polynomial_l1_norm_height (Finset.range n) fun _ => P

theorem support_exponent_le_total_degree_polynomial_l1_norm_height (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem pderiv_total_degree_le_sub_one (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem max_coeff_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (pderiv i P) ≤ P.totalDegree * mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (support_exponent_le_total_degree_polynomial_l1_norm_height P ha i)

variable {τ : Type}

theorem gheight_substitution_term_bound {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, choice_admissibility X b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      mv_polynomial_l1_norm_polynomial_l1_norm_height (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * X ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc mv_polynomial_l1_norm_polynomial_l1_norm_height (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height (C (P.coeff d)) * mv_polynomial_l1_norm_polynomial_l1_norm_height (∏ i ∈ d.support, Q i ^ d i) := mv_polynomial_l1_norm_mul_le _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, X ^ (b * d i) := by
        rw [C_apply, mv_polynomial_l1_norm_monomial]
        refine Nat.mul_le_mul_left _ ((max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * X ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (Nat.mul_le_mul_left _ hsum))

theorem aeval_degree_and_height_bound {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (Q : σ → MvPolynomial τ ℤ)
    (hP : choice_admissibility X a P) (hQ : ∀ i, choice_admissibility X b (Q i)) : choice_admissibility X (a + a * b) (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (gheight_substitution_term_bound hX P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * X ^ (a * b) :=
          (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun d hd => (gheight_substitution_term_bound hX P hP.1 Q hQ hd).2)
      _ = mv_polynomial_l1_norm_polynomial_l1_norm_height P * X ^ (a * b) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hP.2
      _ = X ^ (a + a * b) := (pow_add _ _ _).symm

end l1_norm_and_coefficient_bounds

open l1_norm_and_coefficient_bounds in
theorem mv_polynomial_height_axioms_instance : mv_polynomial_height_axioms := by
  intro σ X a b P P' hX
  have hX1 : 1 ≤ X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩ hab
    exact ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(totalDegree_neg P).le.trans h1, (mv_polynomial_l1_norm_neg P).le.trans h2⟩
  · rintro ⟨h1, h2⟩ ⟨h_coeff_eq_11, h2'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max h1 h_coeff_eq_11).trans (Nat.le_succ _)), ?_⟩
    calc mv_polynomial_l1_norm_polynomial_l1_norm_height (P + P') ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P + mv_polynomial_l1_norm_polynomial_l1_norm_height P' := mv_polynomial_l1_norm_add_le _ _
      _ ≤ X ^ max a b + X ^ max a b :=
        Nat.add_le_add (h2.trans (Nat.pow_le_pow_right hX1 (le_max_left _ _)))
          (h2'.trans (Nat.pow_le_pow_right hX1 (le_max_right _ _)))
      _ = 2 * X ^ max a b := by ring
      _ ≤ X * X ^ max a b := Nat.mul_le_mul_right _ hX
      _ = X ^ (max a b + 1) := by ring
  · rintro ⟨h1, h2⟩ ⟨h_coeff_eq_11, h2'⟩
    exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h1 h_coeff_eq_11),
      (mv_polynomial_l1_norm_mul_le _ _).trans ((Nat.mul_le_mul h2 h2').trans_eq (pow_add _ _ _).symm)⟩
  · rintro i ⟨h1, h2⟩
    refine ⟨(pderiv_total_degree_le_sub_one P i).trans (h1.trans (by omega)), ?_⟩
    calc mv_polynomial_l1_norm_polynomial_l1_norm_height (pderiv i P) ≤ P.totalDegree * mv_polynomial_l1_norm_polynomial_l1_norm_height P := max_coeff_pderiv_le P i
      _ ≤ X ^ b * X ^ b := Nat.mul_le_mul (h1.trans (Nat.lt_pow_self hX).le) h2
      _ = X ^ (2 * b) := by ring
  · intro τ Q hP hQ
    exact aeval_degree_and_height_bound hX1 P Q hP hQ

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
