import Proofs.minkowski_aux_polynomials

namespace bounded_height_framework.algebraic_number_theory_minkowski

open Finset

private lemma mem_degree_interval_iff {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ finsupp_antidiag_union_upto r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [finsupp_antidiag_union_upto, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma component_le_degree {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma base_B_repr_lt {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def finsupp_swap_ranking {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma swap_ranking_strictly_decreases {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ finsupp_antidiag_union_upto r m)
    (hν : ν ∈ finsupp_antidiag_union_upto r m) (h : lex_order_weak i₁ i₂ ν μ) : finsupp_swap_ranking m i₁ i₂ ν < finsupp_swap_ranking m i₁ i₂ μ := by
  have hμm := (mem_degree_interval_iff.1 hμ).2
  have h_inv_power_in_submod := (mem_degree_interval_iff.1 hν).2
  have hμ₁ := component_le_degree μ i₁
  have hμ₂ := component_le_degree μ i₂
  have hν₁ := component_le_degree ν i₁
  have hν₂ := component_le_degree ν i₂
  unfold finsupp_swap_ranking
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact base_B_repr_lt (base_B_repr_lt (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact base_B_repr_lt (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def finsupp_swap_indices {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma finsupp_swap_indices_apply {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    finsupp_swap_indices i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [finsupp_swap_indices, Finsupp.equivMapDomain_apply]

private lemma finsupp_swap_degree_preserved {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (finsupp_swap_indices i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, finsupp_swap_indices_apply]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma finsupp_swap_involution {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    finsupp_swap_indices i₁ i₂ (finsupp_swap_indices i₁ i₂ μ) = μ := by
  ext j
  simp [finsupp_swap_indices_apply]

private def finsupp_degree_bounded_set (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma mem_finsupp_degree_bounded_iff {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ finsupp_degree_bounded_set r k ↔ μ.degree ≤ k := by
  simp only [finsupp_degree_bounded_set, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma finsupp_degree_bounded_card_bound (r k : ℕ) : (finsupp_degree_bounded_set r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : finsupp_degree_bounded_set r 0 ⊆ {0} := by
      intro μ hμ
      rw [mem_finsupp_degree_bounded_iff, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : finsupp_degree_bounded_set r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ finsupp_degree_bounded_set r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [mem_finsupp_degree_bounded_iff] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, mem_finsupp_degree_bounded_iff.2 hk⟩, by simp⟩
      · have kernel_nonzero : ∃ i, μ i ≠ 0 := by
          by_contra cubic_diophantine_bound_for_helper_fn
          simp only [not_exists, not_not] at cubic_diophantine_bound_for_helper_fn
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => cubic_diophantine_bound_for_helper_fn i] at hk
          omega
        obtain ⟨i, hi⟩ := kernel_nonzero
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have bound_add_diophantine_approximation_bounds_7 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have total_coeff_degree : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← bound_add_diophantine_approximation_bounds_7]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ finsupp_degree_bounded_set r k := mem_finsupp_degree_bounded_iff.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using bound_add_diophantine_approximation_bounds_7
    calc (finsupp_degree_bounded_set r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (finsupp_degree_bounded_set r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma finsupp_eq_single_of_degree_eq_value {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem monomial_ordering_and_counting_main_result : monomial_ordering_and_counting := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := finsupp_antidiag_union_upto r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have h_entropy_bound : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => finsupp_swap_ranking m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have v_le_bound_expr : finsupp_swap_ranking m i₁ i₂ μ = finsupp_swap_ranking m i₁ i₂ ν := by
        rcases lt_trichotomy (finsupp_swap_ranking m i₁ i₂ μ) (finsupp_swap_ranking m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (base_B_repr_lt hlt (h_entropy_bound μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (base_B_repr_lt hgt (h_entropy_bound ν hν)))
      have hc : code μ = code ν := by
        simp only [v_le_bound_expr] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact base_B_repr_lt (swap_ranking_strictly_decreases hμ hν h) (h_entropy_bound ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (finsupp_swap_indices i₁ i₂) (finsupp_swap_indices i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [mem_degree_interval_iff, finsupp_swap_degree_preserved]
      exact mem_degree_interval_iff.1 hμ
    · intro μ hμ
      rw [mem_degree_interval_iff, finsupp_swap_degree_preserved]
      exact mem_degree_interval_iff.1 hμ
    · intro μ _
      exact finsupp_swap_involution i₁ i₂ μ
    · intro μ _
      exact finsupp_swap_involution i₁ i₂ μ
    · intro μ _
      rw [finsupp_swap_degree_preserved, finsupp_swap_indices_apply, Equiv.swap_apply_right]
  · calc (finsupp_antidiag_union_upto r m).card ≤ (finsupp_degree_bounded_set r m).card := by
          refine card_le_card fun μ hμ => mem_finsupp_degree_bounded_iff.2 ?_
          exact (mem_degree_interval_iff.1 hμ).2.le
      _ ≤ (r + 1) ^ m := finsupp_degree_bounded_card_bound r m
  · have hsub : (finsupp_antidiag_union_upto r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨mu_exp_bound, total_coeff_degree⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (finsupp_eq_single_of_degree_eq_value total_coeff_degree).symm⟩
      rw [mem_Ico, ← total_coeff_degree]
      exact mem_degree_interval_iff.1 mu_exp_bound
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem monomial_ordering_main_result : monomial_ordering_and_counting := monomial_ordering_and_counting_main_result

end bounded_height_framework.algebraic_number_theory_minkowski
