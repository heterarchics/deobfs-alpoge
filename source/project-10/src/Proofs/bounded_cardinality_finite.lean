module
public import Proofs.discriminant_volume_counting

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private lemma finite_of_bounded_cardinality {α : Type*} {s : Set α} (B : ℝ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → (t.card : ℝ) ≤ B) : s.Finite := by
  by_contra hs
  obtain ⟨t, height_one_spectrum_of_maximal, htc⟩ := Set.Infinite.exists_subset_card_eq hs (⌈B⌉₊ + 1)
  have hB := h t height_one_spectrum_of_maximal
  rw [htc] at hB
  push_cast at hB
  linarith [Nat.le_ceil B]

theorem alias_finite_bounded : final_deduction := by
  intro C field_ext_intro h_change_vars evaluate_at_onepoint h_zero_locus_line σ hσ n X hX
  set P : Set (ℤ × ℤ) := {q | no_high_power_divisibility q.1 q.2 ∧ 0 < σ * elliptic_curve_discriminant q.1 q.2 ∧
    ((σ * elliptic_curve_discriminant q.1 q.2 : ℤ) : ℝ) ≤ X}
  set T₁ : Set (ℤ × ℤ) := {q | q ∈ integer_discriminant_set σ X (X ^ 2) ∧ no_high_power_divisibility q.1 q.2}
  set T₂ : Set (ℤ × ℤ) := {q | q ∈ P ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)}
  have hT₁ : T₁.Finite := (evaluate_at_onepoint σ X (X ^ 2)).subset fun q hq => hq.1
  have hbound : ∀ t : Finset (ℤ × ℤ), (t : Set (ℤ × ℤ)) ⊆ T₂ →
      (t.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := fun t ht =>
    h_zero_locus_line σ hσ n X hX t fun q hq => ⟨(ht hq).1.1, (ht hq).1.2.1, (ht hq).1.2.2, (ht hq).2⟩
  have hT₂ : T₂.Finite := finite_of_bounded_cardinality _ hbound
  have hsplit : P = T₁ ∪ T₂ := by
    ext q
    simp only [P, T₁, T₂, integer_discriminant_set, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h_main_bound_2, hpos, hle⟩
      rcases le_or_gt ((|q.1| ^ 3 : ℤ) : ℝ) (X ^ 2) with h | h
      · exact Or.inl ⟨⟨hpos, hle, h⟩, h_main_bound_2⟩
      · exact Or.inr ⟨⟨h_main_bound_2, hpos, hle⟩, h⟩
    · rintro (⟨⟨hpos, hle, -⟩, h_main_bound_2⟩ | ⟨hP, -⟩)
      · exact ⟨h_main_bound_2, hpos, hle⟩
      · exact hP
  have hdisj : Disjoint T₁ T₂ :=
    Set.disjoint_left.mpr fun q h₁ h₂ => (not_lt.mpr h₁.1.2.2) h₂.2
  have hP : P.Finite := hsplit ▸ hT₁.union hT₂
  refine ⟨hP.toFinset, fun q => hP.mem_toFinset, ?_⟩
  have hcard : (hP.toFinset.card : ℝ) = T₁.ncard + T₂.ncard := by
    rw [← Set.ncard_eq_toFinset_card P hP, hsplit, Set.ncard_union_eq hdisj hT₁ hT₂]
    push_cast
    rfl
  have ncard_bound : (T₂.ncard : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
    rw [Set.ncard_eq_toFinset_card T₂ hT₂]
    exact hbound _ (by simp)
  have hc : unit_discriminant_volume σ ≤ 1 := (h_change_vars σ hσ).2.2.1
  have house_pow_le_pow_house : X ^ ((2 : ℝ) / 3) ≤ X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right (by positivity))
  have h_wilson_identity : 0 ≤ X ^ ((2 : ℝ) / 3) := by positivity
  have hreg := field_ext_intro σ hσ X hX
  rw [hcard, constant_plus_param]
  push_cast
  calc |(T₁.ncard : ℝ) + T₂.ncard - unit_discriminant_volume σ / zeta_sum_10 * X ^ ((5 : ℝ) / 6)|
      ≤ |(T₁.ncard : ℝ) - unit_discriminant_volume σ / zeta_sum_10 * X ^ ((5 : ℝ) / 6)| + T₂.ncard := by
        rw [add_sub_right_comm]
        refine (abs_add_le _ _).trans ?_
        rw [Nat.abs_cast]
    _ ≤ (512 * unit_discriminant_volume σ + 20) * X ^ ((2 : ℝ) / 3) +
        C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := add_le_add hreg ncard_bound
    _ ≤ (1044 + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
        nlinarith

end valuation_height_bounds_4.abc_discriminant_gcd
