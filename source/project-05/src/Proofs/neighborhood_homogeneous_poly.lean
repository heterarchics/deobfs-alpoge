module
public import Proofs.fin_index_encoding_nonvanishing
public import Proofs.additive_derivation_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r t : ℕ}

namespace functor_with_localization_lift

open Classical in
def nonzero_index_set (r t : ℕ) (c : Fin (card_minus_one r t + 1)) : Finset (Fin (card_minus_one r t + 1)) :=
  if ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) then ∅ else
    insert (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none)
      (Finset.univ.image fun j => mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 (some (j, true)))

theorem neighborhood_set_empty_iff (c : Fin (card_minus_one r t + 1)) :
    nonzero_index_set r t c = ∅ ↔ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := by
  unfold nonzero_index_set
  split_ifs with h
  · simp [h]
  · simp [h]

theorem neighborhood_set_mem_cases {c n : Fin (card_minus_one r t + 1)} (h : n ∈ nonzero_index_set r t c) :
    n = mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none ∨
      ∃ j, n = mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) := by
  unfold nonzero_index_set at h
  split_ifs at h
  · simp at h
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨j, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, rfl⟩

theorem none_elem_in_neighborhood {c : Fin (card_minus_one r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) :
    mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none ∈ nonzero_index_set r t c := by
  simp [nonzero_index_set, hc]

theorem some_elem_in_neighborhood {c : Fin (card_minus_one r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (j : Fin t) :
    mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) ∈ nonzero_index_set r t c := by
  simp [nonzero_index_set, hc]

theorem neighborhood_set_inj {c : Fin (card_minus_one r t + 1)} (m : Fin (r + 1))
    (h : mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2 ∈ nonzero_index_set r t c) :
    mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2 = c := by
  have hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := fun hc => by simp [(neighborhood_set_empty_iff c).2 hc] at h
  rcases neighborhood_set_mem_cases h with h' | ⟨j, h'⟩
  · obtain ⟨h1, h2, h3⟩ := cochain_map_injective h'
    exact absurd ⟨by rw [h1], h3⟩ hc
  · obtain ⟨h1, h2, -⟩ := cochain_map_injective h'
    rw [h2]
    exact (index r t).symm_apply_apply c

def homogeneous_poly_construction (c : Fin (card_minus_one r t + 1)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (card_minus_one r t + 1)) k)
    (κ : Fin t → k) : Fin (card_minus_one r t + 1) → MvPolynomial (Fin (card_minus_one r t + 1)) k :=
  ∑ m, Pi.single (mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2) (Q m * X c) -
    Pi.single c (∑ m, Q m * X (mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2)) +
    ∑ j, Pi.single (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) (C (κ j) * X c ^ (d + 1)) -
    Pi.single (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none) (C (∑ j, κ j) * X c ^ (d + 1))

theorem homogeneous_poly_is_homogeneous_neighborhood_homogeneous_units (c : Fin (card_minus_one r t + 1)) (d : ℕ)
    {Q : Fin (r + 1) → MvPolynomial (Fin (card_minus_one r t + 1)) k} (hQ : ∀ m, (Q m).IsHomogeneous d) (κ : Fin t → k)
    (n : Fin (card_minus_one r t + 1)) : (homogeneous_poly_construction c d Q κ n).IsHomogeneous (d + 1) := by
  classical
  have hs : ∀ (a : Fin (card_minus_one r t + 1)) (p : MvPolynomial (Fin (card_minus_one r t + 1)) k),
      p.IsHomogeneous (d + 1) → (if n = a then p else 0).IsHomogeneous (d + 1) := fun a p hp => by
    split_ifs
    · exact hp
    · exact isHomogeneous_zero _ _ _
  have hX : ∀ m, (Q m * X c).IsHomogeneous (d + 1) := fun m => (hQ m).mul (isHomogeneous_X k c)
  have hX' : ∀ m, (Q m * X (mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2)).IsHomogeneous (d + 1) :=
    fun m => (hQ m).mul (isHomogeneous_X k _)
  have hκ : ∀ a : k, (C a * X c ^ (d + 1) : MvPolynomial (Fin (card_minus_one r t + 1)) k).IsHomogeneous (d + 1) :=
    fun a => by simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X_pow c (d + 1))
  simp only [homogeneous_poly_construction, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  refine (((IsHomogeneous.sum _ _ _ fun m _ => hs _ _ (hX m)).sub
    (hs _ _ (IsHomogeneous.sum _ _ _ fun m _ => hX' m))).add
    (IsHomogeneous.sum _ _ _ fun j _ => hs _ _ (hκ _))).sub (hs _ _ (hκ _))

theorem eval_homogeneous_poly_formula {L : Type} [Field L] [Algebra k L] {c : Fin (card_minus_one r t + 1)}
    (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (card_minus_one r t + 1)) k)
    (κ : Fin t → k) {x : Fin (card_minus_one r t + 1) → L} (y : Fin (card_minus_one r t + 1) → L) (hxc : x c ≠ 0)
    (h0 : x (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none) ≠ 0)
    (hj : ∀ j, x (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) ≠ 0) :
    ratio_expression (d + 1) (homogeneous_poly_construction c d Q κ) (nonzero_index_set r t c) c x y =
      ∑ m, aeval x (Q m) * ((x c * y (mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2) -
          x (mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2) * y c) / x c ^ (d + 2)) +
        ∑ j, algebraMap k L (κ j) *
          (y (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) /
              x (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) -
            y (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none) /
              x (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 none)) := by
  classical
  have hw : ∀ m, (if mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2 ∈ nonzero_index_set r t c then
      x c / x (mv_polynomial_var_image r t (index r t c).1 m (index r t c).2.2) else 1) = 1 := fun m => by
    split_ifs with h
    · rw [neighborhood_set_inj m h, div_self hxc]
    · rfl
  have hcc : (if c ∈ nonzero_index_set r t c then x c / x c else 1) = 1 := by split_ifs <;> simp [hxc]
  simp only [homogeneous_poly_construction, subtractive_derivation_height_main, additive_derivation_height_main, finset_sum_derivation_height_main, pi_single, hw, hcc,
    if_pos (none_elem_in_neighborhood hc), if_pos (some_elem_in_neighborhood hc _), map_mul, map_sum, map_pow,
    aeval_X, aeval_C, mul_one]
  simp only [Finset.sum_mul, Finset.sum_div]
  rw [show ∀ A B C D : L, A - B + C - D = (A - B) + (C - D) by intros; ring, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := hj j
    field_simp
    ring

end functor_with_localization_lift
end valuation_height_bounds_4.derivation_height_main
