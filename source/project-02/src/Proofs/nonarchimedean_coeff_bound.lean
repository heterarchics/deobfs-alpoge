import Proofs.dixon_abc_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.composite_algebraic_properties_structure

open NumberField Height Module Polynomial
open adelic_structure
open bounded_height_framework.height_bound_conjectures_2.adelic_structure

namespace nonarchimedean_coeff_bounds

theorem product_bound_by_psi {d : ℕ} (f : Fin d → ℝ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (f i * f j) = ∏ i, f i ^ (d - 1) := by
  have hswap : ∏ i, ∏ j ∈ Finset.Ioi i, f j = ∏ j, ∏ i ∈ Finset.Iio j, f j :=
    Finset.prod_comm' (by intro x y; simp)
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const] at hswap ⊢
  rw [hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Fin.card_Ioi, Fin.card_Iio]
  congr 1
  have := i.isLt
  omega

theorem val_ev_dominated_by_const {E : Type} [Field E] {d : ℕ} (w : AbsoluteValue E ℝ) (hna : IsNonarchimedean w)
    (a : E) (β : Fin d → E) (h : ∀ i, w ((C a * ∏ j, (X - C (β j))).coeff i) ≤ 1) :
    w a * ∏ j, max 1 (w (β j)) ≤ 1 := by
  have hc : (0 : ℝ) < 1 := one_pos
  have hle : (C a * ∏ j, (X - C (β j))).gaussNorm w 1 ≤ 1 := by
    obtain ⟨i, hi⟩ := (C a * ∏ j, (X - C (β j))).exists_eq_gaussNorm w 1
    rw [hi, one_pow, mul_one]
    exact h i
  have h_linear_map_2 : ∀ b : E, max 1 (w b) ≤ (X - C b).gaussNorm w 1 := by
    intro b
    refine max_le ?_ ?_
    · have := (X - C b).le_gaussNorm w zero_le_one 1
      simpa using this
    · have := (X - C b).le_gaussNorm w zero_le_one 0
      simpa using this
  have H_product_rule : ∀ s : Finset (Fin d), ∏ j ∈ s, max 1 (w (β j)) ≤
      (∏ j ∈ s, (X - C (β j))).gaussNorm w 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      rw [← C_1, gaussNorm_C, map_one]
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk, gaussNorm_mul hna hc]
      exact mul_le_mul (h_linear_map_2 _) ih
        (Finset.prod_nonneg fun _ _ => le_max_of_le_left zero_le_one)
        (gaussNorm_nonneg _ _ zero_le_one)
  rw [gaussNorm_mul hna hc, gaussNorm_C] at hle
  calc w a * ∏ j, max 1 (w (β j)) ≤ w a * (∏ j, (X - C (β j))).gaussNorm w 1 :=
        mul_le_mul_of_nonneg_left (H_product_rule _) (w.nonneg a)
    _ ≤ 1 := hle

theorem fin_three_distinct_element {d : ℕ} (hd : 3 ≤ d) (a b : Fin d) : ∃ j, j ≠ a ∧ j ≠ b := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

end nonarchimedean_coeff_bounds
theorem nonarchimedean_coeff_bounds : abc_implies_height_formula_dixon_abc_height_bounds_3 := by
  intro hD E _ _ d g β v hd hg hr h_deg hdisc
  have hna : IsNonarchimedean v.val := fun x y => v.add_le x y
  have hsub : ∀ x y : E, v (x - y) ≤ max (v x) (v y) := by
    intro x y
    rw [sub_eq_add_neg]
    have := v.add_le x (-y)
    rwa [map_neg_eq_map] at this
  have hr' : g = C g.leadingCoeff * ∏ i, (X - C (β i)) := by
    simpa [splits_as_linear_factors] using hr
  obtain ⟨-, hdis⟩ := hD E E g d β hg hr
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hdis
  set a := g.leadingCoeff with ha
  set M : Fin d → ℝ := fun i => max 1 (v (β i)) with hM
  have hM1 : ∀ i, 1 ≤ M i := fun i => le_max_left _ _
  have h_eval_property : ∀ i, v (β i) ≤ M i := fun i => le_max_right _ _
  have omega1_relation : ∀ i, 0 ≤ M i := fun i => zero_le_one.trans (hM1 i)
  have norm_bound_4 : ∀ i, 1 < M i → v (β i) = M i := by
    intro i hi
    rcases lt_max_iff.mp hi with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  have hwa : 0 < v a := FinitePlace.pos_iff.mpr (leadingCoeff_ne_zero.mpr hg)
  have hP : v a * ∏ i, M i ≤ 1 :=
    nonarchimedean_coeff_bounds.val_ev_dominated_by_const v.val hna a β (fun i => by rw [← hr']; exact h_deg i)
  have hdiff : ∀ i j, v (β i - β j) ≤ M i * M j := by
    intro i j
    refine (hsub _ _).trans (max_le ?_ ?_)
    · nlinarith [h_eval_property i, hM1 i, hM1 j, omega1_relation i]
    · nlinarith [h_eval_property j, hM1 i, hM1 j, omega1_relation j]
  have hQ : v a ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, v (β i - β j) ^ 2 = 1 := by
    rw [← hdisc, hdis]
    simp only [map_mul, map_pow, map_prod]
  have hT : ∏ i, ∏ j ∈ Finset.Ioi i, (M i * M j) ^ 2 = (∏ i, M i) ^ (2 * d - 2) := by
    simp_rw [Finset.prod_pow]
    rw [nonarchimedean_coeff_bounds.product_bound_by_psi, Finset.prod_pow, ← pow_mul]
    congr 1
    omega
  have h_card_sum_2 : ∏ i, ∏ j ∈ Finset.Ioi i, v (β i - β j) ^ 2 ≤
      ∏ i, ∏ j ∈ Finset.Ioi i, (M i * M j) ^ 2 :=
    Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => sq_nonneg _)
      (fun i _ => Finset.prod_le_prod₀ (fun j _ => sq_nonneg _)
        (fun j _ => pow_le_pow_left₀ (apply_nonneg v _) (hdiff i j) 2))
  have hP0 : 0 ≤ v a * ∏ i, M i := mul_nonneg hwa.le (Finset.prod_nonneg fun i _ => omega1_relation i)
  have h_product_lower_bound_2 : 1 ≤ (v a * ∏ i, M i) ^ (2 * d - 2) := by
    rw [mul_pow, ← hT, ← hQ]
    exact mul_le_mul_of_nonneg_left h_card_sum_2 (pow_nonneg hwa.le _)
  have hP1 : v a * ∏ i, M i = 1 := by
    refine le_antisymm hP ?_
    by_contra hlt
    push Not at hlt
    have := pow_lt_one₀ hP0 hlt (by omega : 2 * d - 2 ≠ 0)
    linarith
  have hpos : ∀ i, ∀ j ∈ Finset.Ioi i, 0 < v (β i - β j) ^ 2 := by
    have kernel_nonzero : ∏ i, ∏ j ∈ Finset.Ioi i, v (β i - β j) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact zero_ne_one hQ
    intro i j hj
    rw [Finset.prod_ne_zero_iff] at kernel_nonzero
    have := Finset.prod_ne_zero_iff.mp (kernel_nonzero i (Finset.mem_univ _)) j hj
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm this)
  have v_diff_eq_m : ∀ i j, i < j → v (β i - β j) = M i * M j := by
    intro k l exists_compatible_beta
    by_contra kernel_nonzero
    have hlt : v (β k - β l) ^ 2 < (M k * M l) ^ 2 :=
      pow_lt_pow_left₀ (lt_of_le_of_ne (hdiff k l) kernel_nonzero) (apply_nonneg v _) (by norm_num)
    have hstrict : ∏ i, ∏ j ∈ Finset.Ioi i, v (β i - β j) ^ 2 <
        ∏ i, ∏ j ∈ Finset.Ioi i, (M i * M j) ^ 2 := by
      refine Finset.prod_lt_prod₀ (fun i _ => Finset.prod_pos fun j hj => hpos i j hj)
        (fun i _ => Finset.prod_le_prod₀ (fun j _ => sq_nonneg _)
          (fun j _ => pow_le_pow_left₀ (apply_nonneg v _) (hdiff i j) 2))
        ⟨k, Finset.mem_univ _, ?_⟩
      exact Finset.prod_lt_prod₀ (fun j hj => hpos k j hj)
        (fun j _ => pow_le_pow_left₀ (apply_nonneg v _) (hdiff k j) 2)
        ⟨l, Finset.mem_Ioi.mpr exists_compatible_beta, hlt⟩
    have h1 : 1 < (v a * ∏ i, M i) ^ (2 * d - 2) := by
      rw [mul_pow, ← hT, ← hQ]
      exact mul_lt_mul_of_pos_left hstrict (pow_pos hwa _)
    rw [hP1, one_pow] at h1
    exact lt_irrefl _ h1
  have h_lift_preserves_pair : ∀ i j, i ≠ j → v (β i - β j) = M i * M j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact v_diff_eq_m i j h
    · rw [← neg_sub, map_neg_eq_map, v_diff_eq_m j i h, mul_comm]
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k, hk⟩ := Finite.exists_max M
  have pointwise_eq_hyp : ∀ i, i ≠ k → M i = 1 := by
    intro i hik
    by_contra kernel_nonzero
    have hi1 : 1 < M i := lt_of_le_of_ne (hM1 i) (Ne.symm kernel_nonzero)
    have from_membership : 1 < M k := lt_of_lt_of_le hi1 (hk i)
    have h2 := hsub (β k) (β i)
    rw [h_lift_preserves_pair k i (Ne.symm hik), norm_bound_4 k from_membership, norm_bound_4 i hi1, max_eq_left (hk i)] at h2
    nlinarith
  have h_prod_eq_2 : ∏ i, M i = M k :=
    Finset.prod_eq_single k (fun i _ hik => pointwise_eq_hyp i hik) (fun h => absurd (Finset.mem_univ k) h)
  have hinv : (v a)⁻¹ = M k := by
    rw [← h_prod_eq_2]
    exact (eq_inv_of_mul_eq_one_right hP1).symm
  have hnum : (⨆ p : Fin d × Fin d, v (β p.1 - β p.2)) = M k := by
    obtain ⟨j, hjk, -⟩ := nonarchimedean_coeff_bounds.fin_three_distinct_element hd k k
    refine le_antisymm (ciSup_le fun p => ?_) ?_
    · by_cases h : p.1 = p.2
      · rw [h, sub_self, map_zero]
        exact omega1_relation k
      · rw [h_lift_preserves_pair _ _ h]
        by_cases h1 : p.1 = k
        · rw [h1, pointwise_eq_hyp p.2 (fun h2 => h (h1.trans h2.symm)), mul_one]
        · rw [pointwise_eq_hyp p.1 h1, one_mul]
          exact hk _
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove (k, j) ?_
      rw [h_lift_preserves_pair k j (Ne.symm hjk), pointwise_eq_hyp j hjk, mul_one]
  have hden : (⨅ i, ⨆ p : {j // j ≠ i} × {j // j ≠ i}, v (β p.1.1 - β p.2.1)) = 1 := by
    have independent_on_Z : ∀ i, 1 ≤ ⨆ p : {j // j ≠ i} × {j // j ≠ i}, v (β p.1.1 - β p.2.1) := by
      intro i
      obtain ⟨p, hpi, -⟩ := nonarchimedean_coeff_bounds.fin_three_distinct_element hd i i
      obtain ⟨q, h_inv_ge_one, hqp⟩ := nonarchimedean_coeff_bounds.fin_three_distinct_element hd i p
      refine le_ciSup_of_le (Set.finite_range _).bddAbove (⟨p, hpi⟩, ⟨q, h_inv_ge_one⟩) ?_
      rw [h_lift_preserves_pair p q (Ne.symm hqp)]
      exact one_le_mul_of_one_le_of_one_le (hM1 p) (hM1 q)
    refine le_antisymm ((ciInf_le (Set.finite_range _).bddBelow k).trans ?_) (le_ciInf independent_on_Z)
    have : Nonempty ({j // j ≠ k} × {j // j ≠ k}) := by
      obtain ⟨p, hpk, -⟩ := nonarchimedean_coeff_bounds.fin_three_distinct_element hd k k
      exact ⟨(⟨p, hpk⟩, ⟨p, hpk⟩)⟩
    refine ciSup_le fun p => ?_
    by_cases h : p.1.1 = p.2.1
    · rw [h, sub_self, map_zero]
      exact zero_le_one
    · rw [h_lift_preserves_pair _ _ h, pointwise_eq_hyp _ p.1.2, pointwise_eq_hyp _ p.2.2, mul_one]
  unfold dual_number_polynomial_separation_holds
  rw [hnum, hden, div_one, hinv]

end bounded_height_framework.height_bound_conjectures_2.composite_algebraic_properties_structure
