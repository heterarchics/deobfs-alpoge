module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A}

private theorem mem_filtered_poly_iff_coeff {n : ℕ} {G : A[X]} :
    G ∈ filtered_polynomial_submodule F n ↔ ∀ j, (j ≤ n → G.coeff j ∈ F.level (n - j)) ∧ (n < j → G.coeff j = 0) :=
  Iff.rfl

private theorem coeff_product_in_weighted_level {m n a b : ℕ} {G H : A[X]} (hG : G ∈ filtered_polynomial_submodule F m)
    (hH : H ∈ filtered_polynomial_submodule F n) : G.coeff a * H.coeff b ∈ F.level (m + n - (a + b)) := by
  rw [mem_filtered_poly_iff_coeff] at hG hH
  rcases le_or_gt a m with ha | ha
  · rcases le_or_gt b n with hb | hb
    · have h := F.mul_mem ((hG a).1 ha) ((hH b).1 hb)
      rwa [show m - a + (n - b) = m + n - (a + b) by omega] at h
    · simp [(hH b).2 hb]
  · simp [(hG a).2 ha]

private theorem coeff_product_vanishes_beyond_degree {m n a b : ℕ} {G H : A[X]} (hG : G ∈ filtered_polynomial_submodule F m)
    (hH : H ∈ filtered_polynomial_submodule F n) (h : m + n < a + b) : G.coeff a * H.coeff b = 0 := by
  rw [mem_filtered_poly_iff_coeff] at hG hH
  rcases le_or_gt a m with ha | ha
  · simp [(hH b).2 (by omega)]
  · simp [(hG a).2 ha]

theorem polynomial_filtration_monotone_multiplicative_polynomial_filtration_monotone_multiplicative_group_3 : polynomial_filtration_monotone_multiplicative_polynomial_filtration_monotone_multiplicative_group_2 := by
  intro k A _ _ _ F
  refine ⟨fun m n hmn G hG => ?_, ?_, fun m n G H hG hH => ?_⟩
  · rw [mem_filtered_poly_iff_coeff] at hG ⊢
    refine fun j => ⟨fun hj => ?_, fun hj => (hG j).2 (by omega)⟩
    rcases le_or_gt j m with h | h
    · exact F.mono (by omega) ((hG j).1 h)
    · simp [(hG j).2 h]
  · rw [mem_filtered_poly_iff_coeff]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · simpa [Nat.le_zero.mp hj] using F.one_mem
    · simp [coeff_one, hj.ne']
  · rw [mem_filtered_poly_iff_coeff]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [coeff_mul]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
      exact coeff_product_in_weighted_level hG hH
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => coeff_product_vanishes_beyond_degree hG hH ?_
      rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
