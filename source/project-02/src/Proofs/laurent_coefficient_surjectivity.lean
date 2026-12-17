import Proofs.hahn_series_dual_coefficient

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module WithZero hahn_series_dual_coefficient
open scoped Classical LaurentSeries

theorem implies_valuation_approximation_hierarchy_2 (h : level_3_prop) : valuation_approximation_hierarchy.has_log_norm_bound := by
  intro K L _ _ _ _ _ _ x u J left_kernel_of_one_minus_eps d C hd hC k a ha
  obtain ⟨e1, e2⟩ := h.has_laurent_expansion K L x u
  have hu := e1.2 ⟨J, left_kernel_of_one_minus_eps⟩
  have e := fun z => (e2 J left_kernel_of_one_minus_eps z).1
  let T : bounded_element_submodule (k • scaled_y0 x) →ₗ[K] (Fin k → K) := .pi fun i => dual_coefficient_map J 1 _ (-i - 1)
  let S : bounded_element_submodule C →ₗ[K] Dual K (Fin k → K) := ∑ i : Fin k, (dual_coefficient_map J (d u) C i).smulRight (.proj i)
  have hT : ∀ z i, T z i = (J z).coeff (-i - 1) := fun z i => by simp [T, dual_coefficient_map_apply]
  have hS : ∀ φ b, S φ b = ∑ i, b i * (J (φ / d u)).coeff i := fun φ b => by
    simp [S, dual_coefficient_map_apply, LinearMap.sum_apply, mul_comm]
  have p1 : ∀ z : bounded_element_submodule (k • scaled_y0 x), ∀ l < -(k : ℤ), (J z).coeff l = 0 := fun z => (e z k).1 (by simpa using z.2 x)
  have p2 : ∀ φ : bounded_element_submodule C, ∀ l < 0, (J (φ / d u)).coeff l = 0 := fun φ => by
    simpa using (e _ 0).1 ((fifty_times_product_le hd hC hu φ 0).2 (by simpa using φ.2 x))
  have ceiling_quotient_formula : finrank K T.ker ≤ bounded_dimension (0 : valuation_finsupp_type K L) := finrank_bound_by_natDegree _ fun z hz P => by
    rcases eq_or_ne P x with rfl | ne
    · refine (e z 0).2 fun l hl => ?_
      rcases lt_or_ge l (-k) with t | t
      · exact p1 z l t
      · have := (hT z ⟨(-l - 1).toNat, by omega⟩).symm.trans (congrFun hz _)
        rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin k) : ℕ) : ℤ) - 1 = l by simp only; omega] at this
    · simpa [ne] using mem_bounded_iff_valuation_bound.1 z.2 P
  have degree_formula_local_embedding_approximation : finrank K S.ker ≤ bounded_dimension (C - k • scaled_y0 x) := finrank_bound_by_natDegree _ fun φ hφ => mem_bounded_iff_valuation_bound.2 fun P => by
    rcases eq_or_ne P x with rfl | ne
    · have : P.1 φ ≤ exp (C P + -k) := (fifty_times_product_le hd hC hu φ _).1 <| (e _ _).2 fun l hl => by
        rcases lt_or_ge l 0 with t | t
        · exact p2 φ l t
        · have := (hS φ (Pi.single ⟨l.toNat, by omega⟩ 1)).symm.trans (LinearMap.congr_fun hφ _)
          rw [Finset.sum_eq_single ⟨l.toNat, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)] at this
          simpa [max_eq_left t] using this
      simpa [sub_eq_add_neg] using this
    · simpa [ne] using mem_bounded_iff_valuation_bound.1 φ.2 P
  have c := hC.defect_bound_expression hd
  obtain ⟨z, hz⟩ := point_in_open_range_via_stalk T S (fun z φ => by
    have := h.lift_shift_convexity K L x u J left_kernel_of_one_minus_eps d C hd hC (z * φ) fun P ne => by
      simpa [ne] using mem_bounded_iff_valuation_bound.1 (divisor_shift_mul z.2 φ.2) P
    rw [mul_div_assoc, map_mul, valuation_mul_coeff_eq k _ _ (p1 z) (p2 φ)] at this
    simpa only [hS, hT] using this) (v := a) (by
      have c1 := c (k • scaled_y0 x)
      have c2 := c.degree_2.2
      have matrix_divisibility_implies_subspace_preservation : (k • scaled_y0 x).degree = k := by simp
      rw [zero_divisor_content_one] at ceiling_quotient_formula
      rw [finrank_fin_fun]
      change _ ≤ bounded_dimension (k • scaled_y0 x) + bounded_dimension C
      omega) fun φ => (hS φ a).trans (ha φ φ.2)
  exact ⟨z, z.2, fun i => (hT z i).symm.trans (congrFun hz i)⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
