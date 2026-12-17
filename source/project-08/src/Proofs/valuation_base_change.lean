module
public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace elliptic_torsion_valuation

private lemma valuation_12_implies_valuation_2_and_3 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h12 : w.valuation L 12 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have := w.valuation_le_one (K := L) (2 : 𝓞 L)
    convert this using 2; rfl
  have h3 : w.valuation L 3 ≤ 1 := by
    have := w.valuation_le_one (K := L) (3 : 𝓞 L)
    convert this using 2; rfl
  have comp_eq_2 : w.valuation L 2 * (w.valuation L 2 * w.valuation L 3) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num; exact h12
  have h23 : w.valuation L 2 * w.valuation L 3 ≤ 1 := mul_le_one' h2 h3
  have hb : w.valuation L 2 * w.valuation L 3 = 1 := by
    refine le_antisymm h23 ?_
    have := mul_le_of_le_one_left' (a := w.valuation L 2 * w.valuation L 3) h2
    rwa [comp_eq_2] at this
  have ha : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    have := mul_le_of_le_one_right' (a := w.valuation L 2) h3
    rwa [hb] at this
  refine ⟨ha, ?_⟩
  rw [ha, one_mul] at hb
  exact hb

private lemma base_change_x_coord_preserved {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (inductive_step_propagation : WeierstrassCurve L) (P : inductive_step_propagation.toAffine.Point) :
    (Affine.Point.map (W' := inductive_step_propagation) (Algebra.ofId L L')
      (P : (inductive_step_propagation.baseChange L).toAffine.Point)).xRep 0 =
      algebraMap L L' (P.xRep 0) := by
  cases P with
  | zero =>
    change ((0 : (inductive_step_propagation.baseChange L').toAffine.Point)).xRep 0 = algebraMap L L' 1
    rw [Affine.Point.xRep_zero, map_one]; rfl
  | some h => rfl

private lemma x_coordinate_zero_determines_x_rep {K : Type} [Field K] {W : WeierstrassCurve K}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some hP' =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some hQ' =>
      simp only [Affine.Point.xRep_some] at h ⊢
      simpa using h

lemma valuation_bound_under_base_change {L : Type} [Field L] [NumberField L] (inductive_step_propagation : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (T : inductive_step_propagation.toAffine.Point) (l : ℕ) (j₀ : ℤ) (θ ρ : L)
    (p_j_eq_two_false : (j₀ = 1728 ∧ ρ = -1 ∧ w.valuation L inductive_step_propagation.c₄ ^ 3 = w.valuation L inductive_step_propagation.Δ) ∨
      (j₀ = 0 ∧ ρ = θ ∧ w.valuation L inductive_step_propagation.c₆ ^ 2 = w.valuation L inductive_step_propagation.Δ))
    (h12 : w.valuation L 12 = 1) (valuation_subring_integral_2 : T ≠ 0) (analytic_approx : T.xRep 0 ≠ 1)
    (h_u_exists : l • T ≠ 0)
    (morphism_evaluation_at_points : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * inductive_step_propagation.b₂) ^ 6 <
      w.valuation L inductive_step_propagation.Δ) :
    ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
      (e : ℕ) (t₀ : L') (C : VariableChange L')
      (ε : (C • inductive_step_propagation.baseChange L').toAffine.Point ≃+ (inductive_step_propagation.baseChange L').toAffine.Point)
      (T' : (C • inductive_step_propagation.baseChange L').toAffine.Point), 0 < e →
      (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
      C • inductive_step_propagation.baseChange L' = weierstrass_curve_j0_t j₀ t₀ →
      (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
      (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
        w'.valuation L' ((l • T').xRep 0 - j0_scaled_x j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1 := by
  intro L' _ _ _ w' e t₀ C ε T' he boolean_component_weight hC hε hT'
  have hf : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  obtain ⟨h2, h3⟩ := valuation_12_implies_valuation_2_and_3 w h12
  have hu : (C.u : L') ≠ 0 := C.u.ne_zero
  have hb2 : (C • inductive_step_propagation.baseChange L').b₂ = 0 := by
    rw [hC]; unfold weierstrass_curve_j0_t; split_ifs <;> simp [WeierstrassCurve.b₂]
  rw [variableChange_b₂] at hb2
  have hb2' : (inductive_step_propagation.baseChange L').b₂ = algebraMap L L' inductive_step_propagation.b₂ := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  have hr : 12 * C.r = - algebraMap L L' inductive_step_propagation.b₂ := by
    have hu' : ((C.u⁻¹ : L'ˣ) : L') ^ 2 ≠ 0 := pow_ne_zero _ (C.u⁻¹).ne_zero
    have := (mul_eq_zero.mp hb2).resolve_left hu'
    rw [hb2'] at this
    linear_combination this
  have h_prod_measure : T' ≠ 0 := by
    rintro rfl
    apply analytic_approx
    apply hf
    rw [← hT', map_zero, Affine.Point.xRep_zero, map_one]
    rfl
  set tower_monotone_upper : (inductive_step_propagation.baseChange L').toAffine.Point :=
    Affine.Point.map (W' := inductive_step_propagation) (Algebra.ofId L L') (T : (inductive_step_propagation.baseChange L).toAffine.Point) with h_tl_upper_bound
  have h_map_ne_bot : ∀ P : (inductive_step_propagation.baseChange L).toAffine.Point,
      Affine.Point.map (W' := inductive_step_propagation) (Algebra.ofId L L') P = 0 → P = 0 := by
    intro P hP
    apply Affine.Point.map_injective (W' := inductive_step_propagation) (Algebra.ofId L L')
    rw [hP, Affine.Point.map_zero]
  have h_upper_ne_zero : tower_monotone_upper ≠ 0 := fun h => valuation_subring_integral_2 (h_map_ne_bot _ h)
  have epsilon_ne_zero_x : ε T' ≠ 0 := by
    intro h; apply h_prod_measure; exact ε.injective (h.trans (map_zero ε).symm)
  have hxr : (ε T').xRep = tower_monotone_upper.xRep := by
    apply x_coordinate_zero_determines_x_rep epsilon_ne_zero_x h_upper_ne_zero
    rw [hT', h_tl_upper_bound, base_change_x_coord_preserved]
  have pm_intertwining := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have h_tower_map : l • tower_monotone_upper = Affine.Point.map (W' := inductive_step_propagation) (Algebra.ofId L L')
      ((l • T : inductive_step_propagation.toAffine.Point) : (inductive_step_propagation.baseChange L).toAffine.Point) := by
    rw [h_tl_upper_bound]
    exact (map_nsmul (Affine.Point.map (W' := inductive_step_propagation) (Algebra.ofId L L')) l
      (T : (inductive_step_propagation.baseChange L).toAffine.Point)).symm
  have h_phi_expand : ε (l • T') = l • tower_monotone_upper ∨ ε (l • T') = -(l • tower_monotone_upper) := by
    rw [map_nsmul]
    rcases pm_intertwining with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, smul_neg])
  have h_tower_ne_zero : l • tower_monotone_upper ≠ 0 := by
    rw [h_tower_map]; intro h; exact h_u_exists (h_map_ne_bot _ h)
  have h_lt_ne_zero_2 : l • T' ≠ 0 := by
    intro h
    rw [h, map_zero] at h_phi_expand
    rcases h_phi_expand with h' | h'
    · exact h_tower_ne_zero h'.symm
    · exact h_tower_ne_zero (neg_eq_zero.mp h'.symm)
  have hxl : (ε (l • T')).xRep 0 = algebraMap L L' ((l • T).xRep 0) := by
    have : (ε (l • T')).xRep = (l • tower_monotone_upper).xRep := by
      rcases h_phi_expand with h | h
      · rw [h]
      · rw [h, Affine.Point.xRep_neg]
    rw [this, h_tower_map, base_change_x_coord_preserved]
  have e1 := hε _ h_lt_ne_zero_2
  have e2 := hε _ h_prod_measure
  rw [hxl] at e1
  rw [hT'] at e2
  have hv' : ∀ x : L, w.valuation L x = 1 → w'.valuation L' (algebraMap L L' x) = 1 := by
    intro x hx; rw [boolean_component_weight, hx, one_pow]
  have reduction_coordinate_height_dichotomy : w.valuation L 6 = 1 := by
    have : (6 : L) = 2 * 3 := by norm_num
    rw [this, map_mul, h2, h3, one_mul]
  have le_self_pow_six : w'.valuation L' 6 = 1 := by
    have := hv' 6 reduction_coordinate_height_dichotomy; rwa [map_ofNat] at this
  have h_val_eq_one_2 : w'.valuation L' 12 = 1 := by
    have := hv' 12 h12; rwa [map_ofNat] at this
  have h_u_fourth_bound : w'.valuation L' (C.u : L') ^ 12 = w.valuation L inductive_step_propagation.Δ ^ e := by
    rcases p_j_eq_two_false with ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩
    · have h_c_sq_bound : (C • inductive_step_propagation.baseChange L').c₄ = 1296 := by
        rw [hC]; unfold weierstrass_curve_j0_t; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄]; norm_num
      rw [variableChange_c₄] at h_c_sq_bound
      have abs_le_deq : (inductive_step_propagation.baseChange L').c₄ = algebraMap L L' inductive_step_propagation.c₄ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [abs_le_deq] at h_c_sq_bound
      have key : algebraMap L L' inductive_step_propagation.c₄ = 6 ^ 4 * (C.u : L') ^ 4 := by
        have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
        linear_combination (C.u : L') ^ 4 * h_c_sq_bound - algebraMap L L' inductive_step_propagation.c₄ *
          (((C.u⁻¹ : L'ˣ) : L') ^ 3 * (C.u : L') ^ 3 + ((C.u⁻¹ : L'ˣ) : L') ^ 2 * (C.u : L') ^ 2 +
            ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') + 1) * hinv
      have := congrArg (w'.valuation L') key
      rw [boolean_component_weight, map_mul, map_pow, map_pow, le_self_pow_six, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 3 e, pow_mul, this, ← pow_mul]
    · have h_c6_eq : (C • inductive_step_propagation.baseChange L').c₆ = 46656 := by
        rw [hC]; unfold weierstrass_curve_j0_t; simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆]; norm_num
      rw [variableChange_c₆] at h_c6_eq
      have abs_le_bound : (inductive_step_propagation.baseChange L').c₆ = algebraMap L L' inductive_step_propagation.c₆ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      rw [abs_le_bound] at h_c6_eq
      have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
      have key : algebraMap L L' inductive_step_propagation.c₆ = 6 ^ 6 * (C.u : L') ^ 6 := by
        have a6_ne_zero : (((C.u⁻¹ : L'ˣ) : L') * (C.u : L')) ^ 6 = 1 := by rw [hinv, one_pow]
        linear_combination (C.u : L') ^ 6 * h_c6_eq - algebraMap L L' inductive_step_propagation.c₆ * a6_ne_zero
      have := congrArg (w'.valuation L') key
      rw [boolean_component_weight, map_mul, map_pow, map_pow, le_self_pow_six, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 2 e, pow_mul, this, ← pow_mul]
  have h_rotation_invariant : j0_scaled_x j₀ (algebraMap L L' θ) (T'.xRep 0) = algebraMap L L' ρ * T'.xRep 0 := by
    rcases p_j_eq_two_false with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [j0_scaled_x]
  rw [h_rotation_invariant]
  set q := (l • T').xRep 0 - algebraMap L L' ρ * T'.xRep 0 with h_def_q
  have hq : q * (12 * (C.u : L') ^ 2) = algebraMap L L'
      (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * inductive_step_propagation.b₂) := by
    simp only [h_def_q, map_add, map_mul, map_sub, map_ofNat, map_one]
    linear_combination (-12) * e1 + 12 * algebraMap L L' ρ * e2 - (1 - algebraMap L L' ρ) * hr
  have h_val_pos := congrArg (w'.valuation L') hq
  rw [boolean_component_weight, map_mul, map_mul, map_pow, h_val_eq_one_2, one_mul] at h_val_pos
  have hlt : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * inductive_step_propagation.b₂) ^ e <
      w'.valuation L' (C.u : L') ^ 2 := by
    apply lt_of_pow_lt_pow_left' 6
    rw [← pow_mul, mul_comm e 6, pow_mul, ← pow_mul _ 2 6, h_u_fourth_bound]
    exact pow_lt_pow_left₀ morphism_evaluation_at_points zero_le he.ne'
  by_contra hcon
  have h1 : 1 ≤ w'.valuation L' q := not_lt.mp hcon
  have := le_mul_of_one_le_left' (a := w'.valuation L' (C.u : L') ^ 2) h1
  rw [h_val_pos] at this
  exact absurd hlt (not_lt.mpr this)


end elliptic_torsion_valuation

end valuation_height_bounds_4
