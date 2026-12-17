module

public import Proofs.complexity_bound_helpers

public section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open NumberField Module MvPolynomial valuation_height_bounds_4.matrix_filtration_data bounded_height_framework.V.algebraic_independence_bounding

private lemma sum_natAbs_coeff_support_extend {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private lemma sum_nat_abs_coeff_subadditive {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← sum_natAbs_coeff_support_extend P (Finset.subset_union_left (s₂ := Q.support)),
    ← sum_natAbs_coeff_support_extend Q (Finset.subset_union_right (s₁ := P.support)),
    ← sum_natAbs_coeff_support_extend (P + Q) support_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private lemma sum_natAbs_coeff_X_eq_one {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  simp [support_X, coeff_X]

private lemma sum_natAbs_coeff_neg_eq {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private abbrev variable_index_type_quadratic_field_height_bounds (M : ℕ) : Type :=
  ((Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M)) ⊕ Unit ⊕ Fin M

private noncomputable def encoding_polynomial {M : ℕ} (a : Fin M) : MvPolynomial (variable_index_type_quadratic_field_height_bounds M) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) + X (.inl (.inl (.inl a)))

private lemma encoding_polynomial_ball_containment {M g : ℕ} (hg : 2 ≤ g) (a : Fin M) :
    main_estimates_and_descent g (encoding_polynomial a) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans
      (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_) <;>
      simp only [totalDegree_X] <;> omega
  · calc _ ≤ 3 := by
          refine (sum_nat_abs_coeff_subadditive _ _).trans ?_
          rw [sub_eq_add_neg]
          refine (Nat.add_le_add_right (sum_nat_abs_coeff_subadditive _ _) _).trans ?_
          simp only [sum_natAbs_coeff_neg_eq, sum_natAbs_coeff_X_eq_one]
          norm_num
      _ ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private lemma encoding_polynomial_pair_relation_closed {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) (x : K) :
    implicit_point_condition encoding_polynomial (difference_map_on_sum_type e e') (shifted_vector_map e x) fun _ _ => 1 := by
  refine ⟨fun a => ?_, ?_, fun _ _ => by simp, fun _ a => ?_⟩
  · simp [encoding_polynomial, difference_map_on_sum_type, shifted_vector_map]
  · convert one_ne_zero (α := K)
    convert Matrix.det_one (n := Fin M) (R := K)
    ext i j
    simp [encoding_polynomial, pderiv_X, Pi.single_apply, Matrix.one_apply]
  · simp [encoding_polynomial, pderiv_X, Pi.single_apply]

private lemma exists_nonzero_eval_large_set {K : Type} [Field K] {N : ℕ} {S : Set K}
    (hS : (N : ℕ∞) < S.encard) (H : MvPolynomial Unit K) (hH : H ≠ 0) (total_coeff_degree : H.totalDegree ≤ N) :
    ∃ x ∈ S, eval (fun _ => x) H ≠ 0 := by
  obtain ⟨S', subset_card, hS'⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hS)
  have hfin : S'.Finite := Set.finite_of_encard_eq_coe hS'
  by_contra! h
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => hfin.toFinset) (fun _ => ?_)
    fun y hy => ?_)
  · have hcard : hfin.toFinset.card = N + 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), ← Set.Finite.encard_eq_coe_toFinset_card, hS']
      rfl
    rw [hcard]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H _).trans total_coeff_degree)
  · have hy' : y = fun _ => y () := funext fun _ => rfl
    rw [hy']
    exact h _ (subset_card ((Set.Finite.mem_toFinset hfin).mp (hy ())))

theorem main_theorem_good_point_existence : existence_of_good_point_quadratic_field_height_bounds := by
  intro G g M K _ _ e e' T hG hg hK hT
  classical
  set S := T \ Set.range e with h_s_def_3
  have hrange : (Set.range e).encard ≤ M := by
    have : Set.range e = ((Finset.univ.image e : Finset K) : Set K) := by simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact Finset.card_image_le.trans (by simp)
  have hS : ((G g : ℕ) : ℕ∞) < S.encard := by
    by_contra! h
    have : T.encard ≤ ((G g + M : ℕ) : ℕ∞) := by
      calc T.encard ≤ (S ∪ Set.range e).encard := Set.encard_le_encard (by simp [h_s_def_3])
        _ ≤ S.encard + (Set.range e).encard := Set.encard_union_le _ _
        _ ≤ _ := by push_cast; exact add_le_add h hrange
    exact absurd hT (not_lt.mpr this)
  obtain ⟨p, hp, h_j_bound_2⟩ := hG g _ Unit (Fin M) encoding_polynomial
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit]
        nlinarith)
    (fun a => encoding_polynomial_ball_containment (by nlinarith) a) K hK (difference_map_on_sum_type e e')
    ((fun x => (shifted_vector_map e x, fun _ _ => (1 : K))) '' S)
    (by rintro _ ⟨x, _, rfl⟩; exact encoding_polynomial_pair_relation_closed e e' x)
    (fun H hH total_coeff_degree => by
      obtain ⟨x, hx, kernel_nonzero⟩ := exists_nonzero_eval_large_set hS H hH total_coeff_degree
      exact ⟨_, ⟨x, hx, rfl⟩, kernel_nonzero⟩)
  obtain ⟨x, ⟨h_prod_ne_zero, hxe⟩, rfl⟩ := hp
  exact ⟨x, h_prod_ne_zero, fun a h => hxe ⟨a, h.symm⟩, h_j_bound_2⟩

end valuation_height_bounds_4.quadratic_field_height_bounds
