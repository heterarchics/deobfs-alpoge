module

public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma norm_le_of_dvd_valuation_height_bounds_5 {a b : ℤ_[p]} (h : b ∣ a) : ‖a‖ ≤ ‖b‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

private lemma weierstrass_base_change_is_tate_curve (hW : reduction_type_condition W) :
    minimal_model_condition (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) := by
  obtain ⟨h₂, h₄, h₆, hp, h₈⟩ := hW
  simp only [minimal_model_condition, baseChange, map_b₂, map_b₄, map_b₆, map_b₈]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (PadicInt.isUnit_iff.mp h₂ :)
  · exact norm_le_of_dvd_valuation_height_bounds_5 h₄
  · exact norm_le_of_dvd_valuation_height_bounds_5 h₆
  · exact (PadicInt.norm_lt_one_iff_dvd _).mpr hp
  · exact fun h => h₈ (PadicInt.coe_eq_zero.mp h)

private lemma tate_curve_local_height_formula (R : (W.baseChange ℚ_[p]).toAffine.Point) :
    local_height_point (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R =
      max (min ‖R.xRep 0‖ 1) √‖W.b₈‖ := by
  simp [local_height_point, baseChange, map_b₈]

private lemma local_height_one_implies_smooth_point (h_extra_13 : x_coord_norm_lt_one)
    (hW : reduction_type_condition W) {R : (W.baseChange ℚ_[p]).toAffine.Point}
    (hR : local_height_point (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R = 1) :
    R ∈ non_nonsingular_reduction_points W := by
  rcases R with _ | ⟨x, y, h⟩
  · exact zero_in_set_valuation_height_bounds_5 W
  rw [nonsingular_point_complement W h]
  intro hxy
  have hx := h_extra_13 p W x y hW h.1 hxy
  have hb : √‖W.b₈‖ < 1 :=
    (Real.sqrt_lt' one_pos).mpr <|
      by simpa using (PadicInt.norm_lt_one_iff_dvd _).mpr hW.2.2.2.1
  rw [tate_curve_local_height_formula] at hR
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hR
  exact (max_lt ((min_le_left _ _).trans_lt hx) hb).ne hR

open Classical in
theorem main_result_20 : point_structure_chain := by
  intro analyticity_hyp h_extra_13 p _ W P Q hW
  set v := NormedField.toAbsoluteValue ℚ_[p]
  have boolean_component_weight : IsNonarchimedean v := IsUltrametricDist.norm_add_le_max
  have hl := analyticity_hyp ℚ_[p] v _ boolean_component_weight (weierstrass_base_change_is_tate_curve hW) P Q _ _ rfl rfl
  have h₈ : 0 < ‖W.b₈‖ := norm_pos_iff.mpr hW.2.2.2.2
  have hr : 0 < √‖W.b₈‖ := Real.sqrt_pos.mpr h₈
  have hpos (R : (W.baseChange ℚ_[p]).toAffine.Point) : 0 < local_height_point v _ R :=
    hr.trans_le ((le_max_right _ _).trans_eq (tate_curve_local_height_formula R).symm)
  have opaque_X_property_from_group_data (R : (W.baseChange ℚ_[p]).toAffine.Point) (hR : ‖R.xRep 0‖ ^ 2 ≤ ‖W.b₈‖) :
      local_height_point v _ R = √‖W.b₈‖ := by
    rw [tate_curve_local_height_formula]
    exact max_eq_right ((min_le_left _ _).trans (Real.le_sqrt_of_sq_le hR))
  refine ⟨fun hPQ => ?_, fun hP hQ => ?_⟩
  · have hst : local_height_point v _ P = local_height_point v _ Q := by
      rw [tate_curve_local_height_formula, tate_curve_local_height_formula, hPQ]
    have h1 : (1 : ℝ) ∈ ({local_height_point v _ (P + Q), local_height_point v _ (P - Q)} : Multiset ℝ) := by
      rw [hl, hst, min_self, max_self, div_self (hpos Q).ne']
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact .inr (local_height_one_implies_smooth_point h_extra_13 hW h1.symm)
    · exact .inl (local_height_one_implies_smooth_point h_extra_13 hW h1.symm)
  · have hb : v (W.baseChange ℚ_[p]).b₈ = ‖W.b₈‖ := by simp [v, baseChange, map_b₈]
    rw [opaque_X_property_from_group_data P hP, opaque_X_property_from_group_data Q hQ, hb, min_self, max_self, div_self hr.ne', Real.mul_self_sqrt h₈.le,
      div_self h₈.ne', max_eq_right (PadicInt.norm_le_one _)] at hl
    have h1 : local_height_point v _ (P - Q) ∈ ({1, 1} : Multiset  ℝ) := by
      rw [← hl]
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at h1
    exact local_height_one_implies_smooth_point h_extra_13 hW                            h1

end valuation_height_bounds_4
