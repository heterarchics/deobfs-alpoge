module
public import Proofs.bivariate_bijection

@[expose] public section

namespace bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
open bounded_height_framework.valid_construction.hilbert_irreducibility_main

private theorem scaled_point_in_set {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ rational_line_region α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

theorem low_degree_implication_instance : low_degree_implication := by
  intro intro_hypothesis_9 h_intro_35 h_conditional_b f α hP
  by_contra total_coeff_degree
  have h3 : 3 ≤ f.totalDegree := by omega
  have hα : 0 < α := hP.1
  have hinj := hP.2.injOn
  obtain ⟨L, n₀, hL⟩ := h_conditional_b f α hP (h_intro_35 f α hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / α)
  have ly_eq_e_yz : 1 ≤ (k : ℝ) * α := (div_le_iff₀ hα).1 hk
  choose g h_g_d_bound coeff_eval_eq using fun m : ℕ => hP.2.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := intro_hypothesis_9
    (L.image (fun l => (l.1 - Polynomial.C (k : ℚ) * l.2, l.2)) ∪
      (Finset.range n₀).image fun m =>
        (Polynomial.C (((g m).1 : ℚ) - k * (g m).2), Polynomial.C ((g m).2 : ℚ)))
  have h_dvd_discr : ((x : ℤ) + k * y, (y : ℤ)) ∈ {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_line_region α} :=
    scaled_point_in_set hα ly_eq_e_yz x y
  obtain ⟨n, hn⟩ := hP.2.mapsTo h_dvd_discr
  by_cases hlt : n < n₀
  · have hg : g n = ((x : ℤ) + k * y, (y : ℤ)) :=
      hinj (h_g_d_bound n) h_dvd_discr (by rw [coeff_eval_eq n, hn])
    refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0 ?_
    simp only [Polynomial.eval_C, hg]
    push_cast
    ring_nf
  · obtain ⟨l, hl, z, hz, complex_sign_to_zmod2, h_l_zero⟩ := hL n (not_lt.1 hlt)
    have h_z_pow_eq : z = ((x : ℤ) + k * y, (y : ℤ)) := hinj hz h_dvd_discr (by rw [complex_sign_to_zmod2, hn])
    subst h_z_pow_eq
    simp only [Prod.mk.injEq] at h_l_zero
    refine hxy _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, hl, rfl⟩)) n ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, h_l_zero.1, h_l_zero.2]
    push_cast
    ring_nf

end bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
