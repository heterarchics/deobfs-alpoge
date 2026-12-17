import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

namespace discriminant_property_holds

theorem monic_splits_has_roots (f : ℤ[X]) :
    ∃ α : Fin f.natDegree → ℂ, splits_as_linear_factors f α ∧ ∀ z ∈ f.rootSet ℂ, ∃ i, α i = z := by
  set p := f.map (algebraMap ℤ ℂ) with hp
  have total_coeff_degree : p.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hcard : p.roots.card = p.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits p)
  set l := p.roots.toList with hl
  have hlen : l.length = f.natDegree := by rw [Multiset.length_toList, hcard, total_coeff_degree]
  rw [← hlen]
  refine ⟨fun i => l[(i : ℕ)], ?_, ?_⟩
  · unfold splits_as_linear_factors
    rw [Fin.prod_univ_fun_getElem l (fun a => X - C a)]
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at h
    rw [← leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) f]
    exact h.symm
  · intro z hz
    rw [mem_rootSet'] at hz
    have h_eval_vanishes : z ∈ l := by
      rw [hl, Multiset.mem_toList, mem_roots']
      refine ⟨hz.1, ?_⟩
      rw [IsRoot, hp, eval_map, ← aeval_def]
      exact hz.2
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h_eval_vanishes
    exact ⟨⟨i, hi⟩, e⟩

theorem quadratic_integral_bound (α β q x point_y_coordinate : ℂ) (y : ℝ) (hy : 0 < y) (hyc : point_y_coordinate = y) (hx : x = q * point_y_coordinate)
    (hq : ‖α - q‖ ≤ ‖α - β‖) (hqa : q ≠ α) (hqb : q ≠ β) :
    1 / (2 * y ^ 2 * ‖α - q‖) ≤ ‖(α - β) / ((x - α * point_y_coordinate) * (x - β * point_y_coordinate))‖ := by
  subst hyc hx
  have h1 : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  have h2 : 0 < ‖q - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqb)
  have h_rename_ring_hom : ‖q - β‖ ≤ 2 * ‖α - β‖ := by
    calc ‖q - β‖ = ‖(q - α) + (α - β)‖ := by ring_nf
      _ ≤ ‖q - α‖ + ‖α - β‖ := norm_add_le _ _
      _ ≤ 2 * ‖α - β‖ := by rw [norm_sub_rev]; linarith
  have e1 : ‖q * (y : ℂ) - α * y‖ = y * ‖α - q‖ := by
    rw [← sub_mul, norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  have e2 : ‖q * (y : ℂ) - β * y‖ = y * ‖q - β‖ := by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  rw [norm_div, norm_mul, e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h_rename_ring_hom (by positivity : 0 ≤ y ^ 2 * ‖α - q‖)]

theorem digit_value (c S Y X V D : ℝ) (d : ℕ) (hc : 1 ≤ c) (hS : 1 ≤ S) (hY : 1 ≤ Y)
    (hX : |X| ≤ 3 * c * (S * Y)) (hV : |V| ≤ c * S * max |X| |Y| ^ d)
    (hD : |D| ≤ c * S ^ (2 * d - 2)) :
    |V| * |D| ≤ c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by
  have hT : 1 ≤ S * Y := by nlinarith
  have hm : max |X| |Y| ≤ 3 * c * (S * Y) := by
    refine max_le hX ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hV' : |V| ≤ c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by
    calc |V| ≤ c * S * max |X| |Y| ^ d := hV
      _ ≤ c * (S * Y) * (3 * c * (S * Y)) ^ d := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ = c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by ring
  have hD' : |D| ≤ c * (S * Y) ^ (2 * d) := by
    calc |D| ≤ c * S ^ (2 * d - 2) := hD
      _ ≤ c * (S * Y) ^ (2 * d - 2) := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ ≤ c * (S * Y) ^ (2 * d) := by
          gcongr
          omega
  calc |V| * |D| ≤ (c * (3 * c) ^ d * (S * Y) ^ (d + 1)) * (c * (S * Y) ^ (2 * d)) :=
        mul_le_mul hV' hD' (abs_nonneg _) (by positivity)
    _ = c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by ring

end discriminant_property_holds

theorem discriminant_property_holds : discriminant_property := by
  intro hS hT hD d ε hε
  obtain ⟨delta_bound_hypothesis, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hS
  obtain ⟨c0, hc0, hc⟩ := log_height_upper_bound_height_bounds_and_monotonicity d
  set e : ℝ := ε / (3 * d + 1) with e_def
  have he : 0 < e := by positivity
  obtain ⟨B, hB⟩ := hD d e he
  set sl2_triple_module_conversion := max B 1 with hB1
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ d with hK
  have abs_norm_pos_4 : 0 < K := by positivity
  have h_pos_conversion : 0 < sl2_triple_module_conversion := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * sl2_triple_module_conversion * K ^ e),
    div_pos one_pos (mul_pos (mul_pos two_pos h_pos_conversion) (Real.rpow_pos_of_pos abs_norm_pos_4 e)), ?_⟩
  intro f hf hdisc α hα β hβ q hq eval_eq_deriv
  subst hf
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨hS1, -, h_bounded_integral, bounded_integral_power_and_root, -, h_integral_bound⟩ := hc f hfne rfl
  have h_choose_15 : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := h_choose_15 α hα
  have hqb := h_choose_15 β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with h_x_def
  set y : ℤ := (q.den : ℤ) with h_y_def_2
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [h_y_def_2]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [h_x_def, h_y_def_2, Rat.cast_def]
    push_cast
    field_simp
  have y_eq_den : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [h_y_def_2]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) with h_eval_5
  have h_integrality_prop : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ f.natDegree := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize f.natDegree)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [h_y_def_2, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [h_x_def, h_y_def_2, Rat.num_div_den]
    have he : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, he] at h1
    rw [← h_eval_5] at h1
    simpa [h_y_def_2] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ f.natDegree = 0 := by rw [← h_integrality_prop, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, alpha_shift_formula, hmem⟩ := discriminant_property_holds.monic_splits_has_roots f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, g, β', h_nat_degree_le_p, h_find_spec_3, h_ineq_4, fourth_witness, h_degree_bound_7⟩ :=
    hT f f.natDegree x y V αs rfl alpha_shift_formula hcop h_eval_5 hV0
  have ideal_restriction_norm_bound := discriminant_property_holds.quadratic_integral_bound α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 y_eq_den hxC eval_eq_deriv hqa hqb
  have hdiff := h_degree_bound_7 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at ideal_restriction_norm_bound
  have bound_monotone_exponent := (hB g h_nat_degree_le_p (by rw [h_ineq_4]; exact hdisc) (β' a) (fourth_witness a) (β' b) (fourth_witness b)).1
  have h_intro_var2 : discr_bound g = discr_bound f := by simp only [discr_bound, h_ineq_4, h_nat_degree_le_p]
  rw [h_intro_var2, h_find_spec_3, h_ineq_4] at bound_monotone_exponent
  have h_discr_nonzero : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  obtain ⟨hr1, norm_inv_two_real_le_one, -⟩ := delta_bound_hypothesis (V * f.discr)
  have h_radical_le_abs := norm_inv_two_real_le_one h_discr_nonzero
  have ext_implies_cohomological_dimension_growth_bound : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := bounded_integral_power_and_root α hα
    have h2 := bounded_integral_power_and_root β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, y_eq_den, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right ext_implies_cohomological_dimension_growth_bound hy0.le]
  have h_apply_14 := h_integral_bound x y
  rw [← h_eval_5, hyR] at h_apply_14
  have h_third_2 := discriminant_property_holds.digit_value c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) f.natDegree
    hc0 hS1 hy1 hxR h_apply_14 h_bounded_integral
  have radical_le_abs_2 : max_distance (V * f.discr) ≤ K * (size f * q.den) ^ (3 * f.natDegree + 1) := by
    calc max_distance (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := h_radical_le_abs
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := h_third_2
  set T := size f * (q.den : ℝ) with ht_def
  have analytic_approx : 1 ≤ T := by nlinarith
  have house_pow_le_pow_house : max_distance (V * f.discr) ^ e ≤ K ^ e * T ^ ε := by
    calc max_distance (V * f.discr) ^ e ≤ (K * T ^ (3 * f.natDegree + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) radical_le_abs_2 he.le
      _ = K ^ e * T ^ ε := by
          rw [Real.mul_rpow abs_norm_pos_4.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
          congr 2
          have h3 : (3 * (f.natDegree : ℝ) + 1) ≠ 0 := by positivity
          rw [e_def]
          push_cast
          field_simp
  have h_discr_bound_pos : 0 < discr_bound f := by
    unfold discr_bound
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (delta_bound_hypothesis f.discr).1)
      (Real.rpow_pos_of_pos hD0 _))
  have contrapositive_vanishing_witt_vector : 0 < K ^ e := Real.rpow_pos_of_pos abs_norm_pos_4 e
  have h_one_le_t_pow : 0 < T ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hP : ‖β' a - β' b‖ ≤ sl2_triple_module_conversion * discr_bound f * (K ^ e * T ^ ε) := by
    calc ‖β' a - β' b‖ ≤ B * discr_bound f * max_distance (V * f.discr) ^ e := bound_monotone_exponent
      _ ≤ sl2_triple_module_conversion * discr_bound f * max_distance (V * f.discr) ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h_discr_bound_pos.le)
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ sl2_triple_module_conversion * discr_bound f * (K ^ e * T ^ ε) :=
          mul_le_mul_of_nonneg_left house_pow_le_pow_house (mul_pos h_pos_conversion h_discr_bound_pos).le
  have h2 := ideal_restriction_norm_bound.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos (mul_pos two_pos h_pos_conversion) contrapositive_vanishing_witt_vector)
    (mul_pos (mul_pos h_discr_bound_pos (pow_pos hy0 2)) h_one_le_t_pow))]
  convert h2 using 1
  ring


end bounded_height_framework.height_bound_conjectures_2.adelic_structure
