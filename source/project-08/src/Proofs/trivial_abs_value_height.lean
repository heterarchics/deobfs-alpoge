module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve

private theorem j_invariant_formula_diophantine_approximation_and_torsion {F K : Type} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) : j_invariant_variant (W.baseChange K) = algebraMap F K (j_invariant_variant W) := by
  simp [j_invariant_variant, baseChange, map_c₄, map_Δ]

private theorem trivial_abs_value_le_one {K : Type} [Field K] [DecidablePred fun x : K => x = 0] (x : K) :
    AbsoluteValue.trivial (S := ℝ) x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]

private theorem trivial_abs_value_nonarchimedean {K : Type} [Field K] [DecidablePred fun x : K => x = 0] :
    IsNonarchimedean (AbsoluteValue.trivial (R := K) (S := ℝ)) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · exact (trivial_abs_value_le_one _).trans
      ((AbsoluteValue.trivial_apply (S := ℝ) hx).symm.le.trans (le_max_left _ _))

private theorem height_one_spectrum_zero_is_zero {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    local_deficiency w (0 : F) = 0 := by
  simp [local_deficiency]

theorem instance_valuation_height_bounds_5_4 : chain_to_weierstrass_abc := by
  classical
  intro group_morphism_eq_of_hom_eq hint hclosed F _ _ W p T ρ hΔ hp hp3 hT hρ
  have h_delta_ne_zero : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have h_delta_bound_2 : ρ ≠ 0 := by
    rintro rfl
    have h := hint _ AbsoluteValue.trivial _ trivial_abs_value_nonarchimedean h_delta_ne_zero (trivial_abs_value_le_one _)
      (trivial_abs_value_le_one _) (trivial_abs_value_le_one _) (trivial_abs_value_le_one _) p T hp hp3 hT
    rw [← hρ, map_zero, map_zero, AbsoluteValue.trivial_apply h_delta_ne_zero, one_pow] at h
    norm_num at h
  refine ⟨h_delta_bound_2, fun w => ?_⟩
  obtain ⟨v, q, boolean_component_weight, hq, hvx⟩ := group_morphism_eq_of_hom_eq F w
  have house_pow_le_pow_house (x : F) (n : ℕ) (hx : x ≠ 0) :
      v (algebraMap F _ x) ^ n = q ^ (-(n * local_deficiency w x)) := by
    rw [hvx x hx, ← zpow_natCast, ← zpow_mul]
    ring_nf
  have hle (m n : ℤ) : q ^ m ≤ q ^ n ↔ m ≤ n := zpow_le_zpow_iff_right₀ hq
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by have := hp.one_le; omega
  obtain ⟨h_j_bound_2, h_vanishing_graded⟩ := hclosed _ v _ boolean_component_weight h_delta_ne_zero p T hp hp3 hT
  rw [j_invariant_formula_diophantine_approximation_and_torsion, ← hρ] at h_j_bound_2 h_vanishing_graded
  constructor
  · intro hj
    have hj1 : v (algebraMap F _ (j_invariant_variant W)) ≤ 1 := by
      by_cases hj0 : j_invariant_variant W = 0
      · simp [hj0]
      · rw [hvx _ hj0]
        exact zpow_le_one_of_nonpos₀ hq.le (by omega)
    have h := h_j_bound_2 hj1
    rw [← map_ofNat (algebraMap F (AlgebraicClosure F)) 6, house_pow_le_pow_house _ _ (by norm_num), hvx _ h_delta_bound_2,
      hle] at h
    push_cast [hp1] at h
    linarith
  · intro hj
    have hj0 : j_invariant_variant W ≠ 0 := fun h => by simp [h, height_one_spectrum_zero_is_zero] at hj
    rcases h_vanishing_graded (by rw [hvx _ hj0]; exact one_lt_zpow₀ hq (by omega)) with h | h
    · left
      rw [house_pow_le_pow_house _ _ hj0, hvx _ h_delta_bound_2, hle, hp1] at h
      linarith
    · right
      rw [house_pow_le_pow_house _ _ h_delta_bound_2, house_pow_le_pow_house _ _ hj0, ← zpow_add₀ (one_pos.trans hq).ne', ← zpow_zero q] at h
      have := zpow_right_injective₀ (one_pos.trans hq) hq.ne' h
      rw [hp1] at this
      linarith

end valuation_height_bounds_4
