module

public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem p_adic_divisibility_iff_norm_bound (z : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ z ↔ ‖(z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [← PadicInt.norm_def, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

private theorem norm_lower_bound_from_nondivisibility {z : ℤ_[p]} {k : ℕ}
    (h : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ z) : (p : ℝ) ^ (-(k : ℤ)) ≤ ‖(z : ℚ_[p])‖ := by
  rw [p_adic_divisibility_iff_norm_bound, ← PadicInt.norm_def] at h
  rw [← PadicInt.norm_def, ← not_lt, PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one]
  convert h using 3
  push_cast
  ring

private def integral_points_in_set (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∃ x y : ℤ_[p], is_reduction_mod_p_point W x y ∧ x ∈ A ∧ ∃ h, P = .some (x : ℚ_[p]) (y : ℚ_[p]) h}

private theorem negation_preserves_integral_point {W : WeierstrassCurve ℤ_[p]}
    (hW : divisibility_conditions W 1 1 1 1 1) {x y : ℤ_[p]} (hc : is_reduction_mod_p_point W x y)
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    is_reduction_mod_p_point W x (-y - W.a₁ * x - W.a₃) ∧ ∃ h',
      -(.some (x : ℚ_[p]) (y : ℚ_[p]) h : (W.baseChange ℚ_[p]).toAffine.Point) =
        .some (x : ℚ_[p]) ((-y - W.a₁ * x - W.a₃ : ℤ_[p]) : ℚ_[p]) h' := by
  obtain ⟨ha₁, -, ha₃, -, -⟩ := hW
  rw [pow_one] at ha₁ ha₃
  have hy : (W.baseChange ℚ_[p]).toAffine.negY x y = ((-y - W.a₁ * x - W.a₃ : ℤ_[p]) : ℚ_[p]) := by
    simp [Affine.negY, PadicInt.algebraMap_apply]
  refine ⟨⟨(Affine.equation_neg x y).2 hc.1, hc.2.1,
    ((dvd_neg.2 hc.2.2).sub (dvd_mul_of_dvd_left ha₁ _)).sub ha₃⟩,
    hy ▸ (Affine.nonsingular_neg _ _).2 h, ?_⟩
  rw [Affine.Point.neg_some]
  congr 1

open Classical in
theorem main_result_chain_to_conductor_bound : chain_to_conductor_bound := by
  intro valuation_bounds_3 h_valuation_norm h_eval_formulas p _ W m hW ⟨S, T, hS, hT, hcov, hlen⟩
  have hsub : non_nonsingular_reduction_points W ⊆ AddSubgroup.closure (non_nonsingular_reduction_points W) :=
    AddSubgroup.subset_closure
  have hr (k : ℕ) : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hlt {x y : ℤ_[p]} (hc : is_reduction_mod_p_point W x y) : ‖(x : ℚ_[p])‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd x).2 hc.2.1
  refine (valuation_bounds_3 _ (AddSubgroup.closure (non_nonsingular_reduction_points W)) (S.map (integral_points_in_set W))
    (T.map (integral_points_in_set W)) ?_ ?_ ?_).imp_right fun h ↦ h.trans ?_
  · simp only [List.mem_map]
    rintro _ ⟨A, hA, rfl⟩ _ ⟨x₁, y₁, hc₁, hx₁, h₁, rfl⟩ _ ⟨x₂, y₂, hc₂, hx₂, h₂, rfl⟩
    obtain ⟨h_c_bound_3, h₂', he⟩ := negation_preserves_integral_point hW hc₂ h₂
    obtain ⟨k, hD, hN⟩ := hS A hA _ _ _ _ hc₁ h_c_bound_3 hx₁ hx₂
    rw [sub_eq_add_neg, he]
    refine hsub (h_eval_formulas p W _ _ _ _ h₁ h₂' _ hW (hlt hc₁) (hlt hc₂) (hr k) (Or.inr ⟨?_, ?_⟩))
    · exact_mod_cast (p_adic_divisibility_iff_norm_bound _ k).1 hD
    · exact_mod_cast norm_lower_bound_from_nondivisibility hN
  · simp only [List.mem_map]
    rintro _ ⟨B, hB, rfl⟩ _ ⟨x₁, y₁, hc₁, hx₁, h₁, rfl⟩ _ ⟨x₂, y₂, hc₂, hx₂, h₂, rfl⟩
    obtain ⟨k, hk⟩ := hT B hB
    obtain ⟨-, h₂', he⟩ := negation_preserves_integral_point hW hc₂ h₂
    have hx : ‖(x₁ : ℚ_[p]) - x₂‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      exact_mod_cast (p_adic_divisibility_iff_norm_bound _ k).1 (dvd_sub (hk x₁ y₁ hc₁ hx₁).1 (hk x₂ y₂ hc₂ hx₂).1)
    by_cases hy : (p : ℤ_[p]) ^ (k + 1) ∣ y₁ - y₂
    · left
      have hy' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := fun h =>
        (hk x₂ y₂ hc₂ hx₂).2 (by convert dvd_sub h hy using 1; ring)
      rw [sub_eq_add_neg, he]
      refine hsub (h_eval_formulas p W _ _ _ _ h₁ h₂' _ hW (hlt hc₁) (hlt hc₂) (hr k) (Or.inl ⟨hx, ?_⟩))
      exact_mod_cast norm_lower_bound_from_nondivisibility hy'
    · right
      refine hsub (h_eval_formulas p W _ _ _ _ h₁ h₂ _ hW (hlt hc₁) (hlt hc₂) (hr k) (Or.inl ⟨hx, ?_⟩))
      exact_mod_cast norm_lower_bound_from_nondivisibility hy
  · intro g
    by_cases hg : g ∈ non_nonsingular_reduction_points W
    · exact Or.inl (hsub hg)
    right
    obtain _ | ⟨x, y, h⟩ := g
    · exact absurd (zero_in_set_valuation_height_bounds_5 W) hg
    rw [nonsingular_point_complement, not_not] at hg
    obtain ⟨hx, hy⟩ := h_valuation_norm p W x y hW h.1 hg
    obtain ⟨x, rfl⟩ : ∃ x' : ℤ_[p], (x' : ℚ_[p]) = x := ⟨⟨x, hx.le⟩, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : ℤ_[p], (y' : ℚ_[p]) = y := ⟨⟨y, hy.le⟩, rfl⟩
    have hc : is_reduction_mod_p_point W x y :=
      ⟨(Affine.map_equation W (f := algebraMap ℤ_[p] ℚ_[p])
        (fun a b hab => Subtype.ext (by simpa [PadicInt.algebraMap_apply] using hab)) x y).1 h.1,
        (PadicInt.norm_lt_one_iff_dvd x).1 hx, (PadicInt.norm_lt_one_iff_dvd y).1 hy⟩
    exact (hcov x y hc).imp (fun ⟨A, hA, hxA⟩ => ⟨_, List.mem_map_of_mem hA, x, y, hc, hxA, h, rfl⟩)
      fun ⟨B, hB, hxB⟩ => ⟨_, List.mem_map_of_mem hB, x, y, hc, hxB, h, rfl⟩
  · simp only [List.length_map]
    omega

end valuation_height_bounds_4
