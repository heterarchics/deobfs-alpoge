module
public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

open Classical in
private lemma variable_change_x_coordinate_transform (h_cone_admissibility : variable_change_x_scaling) (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) :
    ∃ e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r := by
  have hW : C.baseChange ℚ_[p] • W.baseChange ℚ_[p] = (C • W).baseChange ℚ_[p] :=
    map_variableChange W C _
  have h := h_cone_admissibility ℚ_[p] (W.baseChange ℚ_[p]) (C.baseChange ℚ_[p])
  rw [hW] at h
  exact h

open Classical in
private lemma variable_change_preserves_smooth_points (box_extension_bound : norm_preservation_property) (h_intro_var_7 : variable_change_invariance)
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r)
    (P : ((C • W).baseChange ℚ_[p]).toAffine.Point) :
    P ∈ non_nonsingular_reduction_points (C • W) ↔ e P ∈ non_nonsingular_reduction_points W := by
  cases P with
  | zero =>
    refine iff_of_true (zero_in_set_valuation_height_bounds_5 _) ?_
    convert zero_in_set_valuation_height_bounds_5 W
    exact map_zero e
  | some x y h =>
    have kernel_nonzero : e (.some x y h) ≠ 0 :=
      (map_ne_zero_iff e e.injective).2 (Affine.Point.some_ne_zero h)
    have hx := he _ (Affine.Point.some_ne_zero h)
    generalize e (.some x y h) = Q at kernel_nonzero hx ⊢
    cases Q with
    | zero => exact absurd rfl kernel_nonzero
    | some X Y h' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
      obtain ⟨q_exists, h_preimage_covering⟩ := h_intro_var_7 p W C x y X _ hx rfl
      rw [nonsingular_point_complement, nonsingular_point_complement, not_iff_not, h_preimage_covering]
      have hXY := q_exists.1 h.1
      exact ⟨fun hs => box_extension_bound p W X _ X Y hXY h'.1 hs (by simp),
        fun hs => box_extension_bound p W X Y X _ h'.1 hXY hs (by simp)⟩

theorem main_implication_chain_holds_valuation_height_bounds_5_5 : variable_change_invariance_chain := by
  classical
  intro h_cone_admissibility box_extension_bound h_intro_var_7 p _ W C
  obtain ⟨e, he⟩ := variable_change_x_coordinate_transform h_cone_admissibility W C
  have himage : e '' non_nonsingular_reduction_points (C • W) = non_nonsingular_reduction_points W := by
    ext Q
    refine ⟨fun ⟨P, hP, hPQ⟩ => hPQ ▸ (variable_change_preserves_smooth_points box_extension_bound h_intro_var_7 W C e he P).1 hP,
      fun hQ => ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩⟩
    rw [variable_change_preserves_smooth_points box_extension_bound h_intro_var_7 W C e he, e.apply_symm_apply]
    exact hQ
  rw [conductor_exponent_at_p, conductor_exponent_at_p, ← himage, ← AddSubgroup.index_map_equiv _ e, AddMonoidHom.map_closure]
  rfl

end valuation_height_bounds_4
