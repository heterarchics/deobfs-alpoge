import Proofs.derivation_height_bundle

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {σ τ : Type}

section Size

def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (support_add (p := P) (q := Q)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem neg_algebraic_independence_bounding (P : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (-P) = sum_abs_coeffs_bounded_complexity_framework P := by
  simp [sum_abs_coeffs_bounded_complexity_framework, support_neg, Int.natAbs_neg]

theorem height_monomial_le_coeff_natAbs (m : σ →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

theorem height_one_number_field_approximation_and_witt_vectors_2 : sum_abs_coeffs_bounded_complexity_framework (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, height_monomial_le_coeff_natAbs]; rfl

theorem sum_le_algebraic_independence_bounding {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  refine Finset.induction_on s (by simp [sum_abs_coeffs_bounded_complexity_framework]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

theorem height_mul_le_mul_height (P Q : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
  calc sum_abs_coeffs_bounded_complexity_framework (P * Q)
      = sum_abs_coeffs_bounded_complexity_framework (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        rw [h]
    _ ≤ ∑ a ∈ P.support, sum_abs_coeffs_bounded_complexity_framework (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        sum_le_algebraic_independence_bounding _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_algebraic_independence_bounding _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => height_monomial_le_coeff_natAbs _ _))
    _ = sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
        unfold sum_abs_coeffs_bounded_complexity_framework
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem maxCoeff_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : sum_abs_coeffs_bounded_complexity_framework (P ^ k) ≤ sum_abs_coeffs_bounded_complexity_framework P ^ k := by
  induction k with
  | zero => simp [height_one_number_field_approximation_and_witt_vectors_2]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (height_mul_le_mul_height _ _).trans (Nat.mul_le_mul_right _ ih)

theorem height_finset_prod_le_number_field_approximation_and_witt_vectors {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∏ j ∈ s, f j) ≤ ∏ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  refine Finset.induction_on s (by simp [height_one_number_field_approximation_and_witt_vectors_2]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (height_mul_le_mul_height _ _).trans (Nat.mul_le_mul_left _ ih)

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem monomial_genericity {g e : ℕ} (b : σ) (he : e ≤ g) : bounded_height_number_field_structure g (X b ^ e : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact he, ?_⟩
  have h := height_monomial_le_coeff_natAbs (Finsupp.single b e) (1 : ℤ)
  rw [← X_pow_eq_monomial] at h
  change sum_abs_coeffs_bounded_complexity_framework _ ≤ _
  rw [h]
  exact Nat.one_le_two_pow

theorem degree_of_variable {g : ℕ} (a : σ) (hg : 1 ≤ g) : bounded_height_number_field_structure g (X a : MvPolynomial σ ℤ) := by
  simpa using monomial_genericity (g := g) a hg

theorem bounded_degree_bind1 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (φ : σ → MvPolynomial τ ℤ)
    (hφ : ∀ a, φ a = 0 ∨ ∃ l, φ a = X l) : bounded_height_number_field_structure g (bind₁ φ P) := by
  have h1 : ∀ a, (φ a).totalDegree ≤ 1 ∧ sum_abs_coeffs_bounded_complexity_framework (φ a) ≤ 1 := fun a => by
    rcases hφ a with h | ⟨l, h⟩ <;> rw [h]
    · simp [sum_abs_coeffs_bounded_complexity_framework]
    · refine ⟨(totalDegree_X l).le, ?_⟩
      show sum_abs_coeffs_bounded_complexity_framework (monomial (Finsupp.single l 1) (1 : ℤ)) ≤ 1
      rw [height_monomial_le_coeff_natAbs]
      simp
  have hm : ∀ m ∈ P.support, (bind₁ φ (monomial m (P.coeff m))).totalDegree ≤ g ∧
      sum_abs_coeffs_bounded_complexity_framework (bind₁ φ (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs := by
    intro m hm
    rw [bind₁_monomial]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans (le_trans ?_ ((le_totalDegree hm).trans hP.1))
      rw [Finsupp.sum]
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (h1 i).1).trans_eq (mul_one _))
    · refine (height_mul_le_mul_height _ _).trans ?_
      rw [C_apply, height_monomial_le_coeff_natAbs]
      refine le_trans (Nat.mul_le_mul_left _ ((height_finset_prod_le_number_field_approximation_and_witt_vectors _ _).trans
        (Finset.prod_le_one fun i _ =>
          (maxCoeff_pow_le _ _).trans (pow_le_one₀ (Nat.zero_le _) (h1 i).2)))) (by rw [mul_one])
  have hsum : bind₁ φ P = ∑ m ∈ P.support, bind₁ φ (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' => (hm m hm').1), ?_⟩
  change sum_abs_coeffs_bounded_complexity_framework _ ≤ _
  exact ((sum_le_algebraic_independence_bounding _ _).trans (Finset.sum_le_sum fun m hm' => (hm m hm').2)).trans hP.2

theorem sum_equiv_valuation_bound {g : ℕ} {A B : MvPolynomial σ ℤ} (hA : bounded_height_number_field_structure g A) (hB : bounded_height_number_field_structure g B) (l : σ) :
    bounded_height_number_field_structure (g + 1) (X l * B - A) := by
  have hneg : -A = C (-1) * A := by simp
  rw [sub_eq_add_neg, hneg]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_)), ?_⟩
  · rw [totalDegree_X]; have := hB.1; omega
  · rw [totalDegree_C]; have := hA.1; omega
  · change sum_abs_coeffs_bounded_complexity_framework _ ≤ _
    rw [← hneg]
    refine (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans ?_
    rw [neg_algebraic_independence_bounding]
    have hX : sum_abs_coeffs_bounded_complexity_framework (X l * B) ≤ sum_abs_coeffs_bounded_complexity_framework B := by
      refine (height_mul_le_mul_height _ _).trans ?_
      show sum_abs_coeffs_bounded_complexity_framework (monomial (Finsupp.single l 1) (1 : ℤ)) * _ ≤ _
      rw [height_monomial_le_coeff_natAbs]
      simp
    have hA2 : sum_abs_coeffs_bounded_complexity_framework A ≤ 2 ^ g := hA.2
    have etale_lifting_3 : sum_abs_coeffs_bounded_complexity_framework B ≤ 2 ^ g := hB.2
    rw [pow_succ]
    omega

end Size

end bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds
