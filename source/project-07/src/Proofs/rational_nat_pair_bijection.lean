module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

namespace nonneg_quadrant_nat_characterization

theorem nonneg_rational_pair_is_nat {z : ℤ × ℤ} (h : ((z.1 : ℚ), (z.2 : ℚ)) ∈ gowers_sphere_energy_bounds) :
    ∃ x y : ℕ, z = ((x : ℤ), (y : ℤ)) := by
  have integral_valued_implies_bounded_denominator : (0 : ℚ) ≤ z.1 := h.1
  have norm_inv_two_rat_le_one : (0 : ℚ) ≤ z.2 := h.2
  have h1 : 0 ≤ z.1 := by exact_mod_cast integral_valued_implies_bounded_denominator
  have h2 : 0 ≤ z.2 := by exact_mod_cast norm_inv_two_rat_le_one
  exact ⟨z.1.toNat, z.2.toNat, Prod.ext (by simp [h1]) (by simp [h2])⟩

theorem nat_pair_in_rational_set (x y : ℕ) : ((((x : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ gowers_sphere_energy_bounds := by
  simp [gowers_sphere_energy_bounds]

end nonneg_quadrant_nat_characterization

open nonneg_quadrant_nat_characterization in
theorem main_implication_chain_b_holds : main_implication_chain_b_hilbert_irreducibility_main := by
  intro house_degree_bound h_conditional_b intro_hypothesis_9 h_intro_14 h_height_bound_lin h_extra_24 f ⟨e, he⟩
  by_contra total_coeff_degree
  have h3 : 3 ≤ f.totalDegree := by omega
  have hinj : Set.InjOn (val f) {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ gowers_sphere_energy_bounds} := by
    intro z hz w hw hzw
    obtain ⟨x, y, rfl⟩ := nonneg_rational_pair_is_nat hz
    obtain ⟨x', y', rfl⟩ := nonneg_rational_pair_is_nat hw
    rw [he, he] at hzw
    have hxy : (x, y) = (x', y') := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at hxy
    rw [hxy.1, hxy.2]
  have hsurj : ∀ n : ℕ, val f (((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)) = n := by
    intro n
    rw [he]
    simp
  rcases house_degree_bound f h3 with hS | hL | hT | ⟨-, hB⟩
  · obtain ⟨L, n₀, hL⟩ := h_conditional_b f gowers_sphere_energy_bounds (Or.inl rfl) hS fun n =>
      ⟨_, nat_pair_in_rational_set _ _, hsurj n⟩
    classical
    obtain ⟨x, y, hxy⟩ := intro_hypothesis_9 (L ∪ (Finset.range n₀).image fun n =>
      (Polynomial.C ((e.symm n).1 : ℚ), Polynomial.C ((e.symm n).2 : ℚ)))
    by_cases hn : e (x, y) < n₀
    · refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e (x, y), Finset.mem_range.2 hn, rfl⟩)) 0 ?_
      simp
    · obtain ⟨l, hl, z, hz, complex_sign_to_zmod2, h_l_zero⟩ := hL _ (not_lt.1 hn)
      obtain ⟨x', y', rfl⟩ := nonneg_rational_pair_is_nat hz
      rw [he] at complex_sign_to_zmod2
      have hxy' : (x', y') = (x, y) := e.injective (by exact_mod_cast complex_sign_to_zmod2)
      simp only [Prod.mk.injEq] at hxy'
      obtain ⟨rfl, rfl⟩ := hxy'
      exact hxy l (Finset.mem_union_left _ hl) _ (by simpa using h_l_zero)
  · exact h_intro_14 f gowers_sphere_energy_bounds hL hinj
  · obtain ⟨n, hn⟩ := h_extra_24 f (h_height_bound_lin f hT)
    exact hn ⟨_, hsurj n⟩
  · refine hB ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := nonneg_rational_pair_is_nat hz
    rw [he]
    exact_mod_cast Nat.zero_le _

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
