module
public import Proofs.coprime_factorization_bounds
public import Proofs.poly_height_liouville_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

theorem homogeneous_poly_eval_bound_diophantine_approximation_bounds_3 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) {x y : ℤ} {X : ℝ}
    (hx : |(x : ℝ)| ≤ X) (hy : |(y : ℝ)| ≤ X) : |(eval_two_var F x y : ℝ)| ≤ continuity_law_structure F * X ^ d := by
  unfold eval_two_var continuity_law_structure
  rw [eval_eq', Finset.sum_mul]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have total_coeff_degree : a.degree = d := by
    by_contra h
    exact (mem_support_iff.mp ha) (hF.coeff_eq_zero h)
  rw [← total_coeff_degree, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  fin_cases i
  · simpa using hx
  · simpa using hy

theorem homogeneous_poly_approximation_bound {d k Q R : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hdk : d ≤ k)
    (h_intro_var_54 : R ≤ k) (hk : 2 ≤ k) (hL : 1 ≤ continuity_law_structure F) (hQ : (Q : ℝ) * Real.log (continuity_law_structure F) ≤ J) (j : index_type_b_diophantine_approximation_bounds_3 R) :
    height_bound_algebraic_independence k Q J (constraint_polynomials_diophantine_approximation_bounds_3 F R j) := by
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL)) hQ
  have small : ∀ P : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ, P.totalDegree ≤ k → (∀ a, |P.coeff a| ≤ 1) →
      height_bound_algebraic_independence k Q J P := fun P hP hc => ⟨hP, fun a => by
        rw [Liouville.valuation_unit_eq_zero (hc a), mul_zero]
        exact left_kernel_of_one_minus_eps⟩
  have diff : ∀ s t : index_type_a_diophantine_approximation_bounds_3 R →₀ ℕ, s ≠ t → ∀ a,
      |(monomial s (1 : ℤ) - monomial t 1).coeff a| ≤ 1 := by
    intro s t hst a
    rw [coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans h2.symm) hst | simp
  have hXm : ∀ i : index_type_a_diophantine_approximation_bounds_3 R, (X i : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ) = monomial (Finsupp.single i 1) 1 :=
    fun _ => rfl
  rcases j with j | e
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have h0 : constraint_polynomials_diophantine_approximation_bounds_3 F R (Sum.inl 0) = X (Sum.inl 2) - rename (embed_fin2 R) F := rfl
      rw [h0]
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        ((totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk))), fun a => ?_⟩
      have hinj : Function.Injective (embed_fin2 R) := by
        intro i i' h
        simpa [embed_fin2] using h
      have hc : |(((X (Sum.inl 2) - rename (embed_fin2 R) F : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ).coeff a : ℤ) : ℝ)|
          ≤ continuity_law_structure F := by
        rw [coeff_sub, coeff_X]
        by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (embed_fin2 R) = a
        · obtain ⟨u, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          have hr : (Sum.inl 2 : index_type_a_diophantine_approximation_bounds_3 R) ∉ Set.range (embed_fin2 R) := by
            rintro ⟨i, hi⟩
            fin_cases i <;> simp [embed_fin2] at hi
          have kernel_nonzero : Finsupp.single (Sum.inl 2 : index_type_a_diophantine_approximation_bounds_3 R) 1 ≠ u.mapDomain (embed_fin2 R) := by
            intro h'
            have := congrArg (fun f => f (Sum.inl 2)) h'
            simp [Finsupp.mapDomain_of_notMem_range _ _ hr] at this
          simp only [kernel_nonzero, ↓reduceIte, zero_sub, Int.cast_neg, abs_neg]
          exact Liouville.coeff_abs_bounded_by_norm F u
        · push Not at h
          rw [coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), sub_zero]
          split_ifs
          · simpa using hL
          · simpa using Liouville.poly_height_nonneg_liouville_contradiction F
      have h1 := Liouville.log_bounded_by_real hL hc
      calc (Q : ℝ) * negation_vector ((X (Sum.inl 2) - rename (embed_fin2 R) F : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ).coeff a)
          ≤ Q * Real.log (continuity_law_structure F) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ J := hQ
    · have h0 : constraint_polynomials_diophantine_approximation_bounds_3 F R (Sum.inl 1) = X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4) := rfl
      rw [h0]
      refine small _ ((totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X]; omega)))) ?_
      rw [hXm, hXm, hXm, monomial_mul_monomial, one_mul]
      refine diff _ _ ?_
      intro h'
      have := congrArg (fun f => f (Sum.inl 1)) h'
      simp at this
  · have h0 : constraint_polynomials_diophantine_approximation_bounds_3 F R (Sum.inr e) = X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1)) :=
      rfl
    rw [h0]
    have he := e.isLt
    refine small _ ((totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
      ((totalDegree_mul _ _).trans ?_))) ?_
    · refine (add_le_add (totalDegree_pow _ _) (totalDegree_X _).le).trans ?_
      rw [totalDegree_X]
      omega
    · rw [X_pow_eq_monomial, hXm, hXm, monomial_mul_monomial, one_mul]
      refine diff _ _ ?_
      intro h'
      have := congrArg (fun f => f (Sum.inl 2)) h'
      simp at this

theorem general_approximation_bound {k Q R : ℕ} {J : ℝ} (hk : 1 ≤ k) (left_kernel_of_one_minus_eps : 0 ≤ J) (j : ℕ) (f : index_type_diophantine_approximation_bounds_3 R) :
    height_bound_algebraic_independence k Q J (weight_polynomials R j f) := by
  have key : ∀ P : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) →
      height_bound_algebraic_independence k Q J P := fun P hP hc => ⟨hP.trans hk, fun a => by
        rw [Liouville.valuation_unit_eq_zero (hc a), mul_zero]
        exact left_kernel_of_one_minus_eps⟩
  have hX : ∀ i : index_type_a_diophantine_approximation_bounds_3 R, height_bound_algebraic_independence k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X]
      split_ifs <;> simp
  have h1 : height_bound_algebraic_independence k Q J (1 : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> rcases f with f | e
  · obtain rfl | rfl : f = 0 ∨ f = 1 := by fin_cases f <;> simp
    · exact hX _
    · exact h1
  · exact hX _
  · obtain rfl | rfl : f = 0 ∨ f = 1 := by fin_cases f <;> simp
    · exact hX _
    · exact hX _
  · exact h1

end bounded_height_framework.diophantine_approximation_bounds_2
