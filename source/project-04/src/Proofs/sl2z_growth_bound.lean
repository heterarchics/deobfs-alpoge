module
public import Proofs.bounded_holomorphic_upper_half
public import Mathlib.NumberTheory.Modular

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

theorem sl2z_action_im_bound_upper_half_plane (γ : SL(2, ℤ)) (z : ℍ) : (γ • z).im ≤ max z.im z.im⁻¹ := by
  have hy : 0 < z.im := z.im_pos
  have hN : 0 < Complex.normSq (denom γ z) := normSq_denom_pos _ z.im_ne_zero
  have hnorm : Complex.normSq (denom γ z) =
      ((γ 1 0 : ℝ) * z.re + γ 1 1) ^ 2 + ((γ 1 0 : ℝ) * z.im) ^ 2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp
    ring
  rw [ModularGroup.im_smul_eq_div_normSq]
  by_cases hc : γ 1 0 = 0
  · have hd : γ 1 1 ≠ 0 := by
      intro hd
      have h := γ.det_coe
      rw [Matrix.det_fin_two, hc, hd] at h
      simp at h
    have moller_column_decomposition : (1 : ℝ) ≤ (γ 1 1 : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ γ 1 1 ^ 2 := by
        have := Int.one_le_abs hd
        nlinarith [sq_abs (γ 1 1)]
      exact_mod_cast h1
    have hN1 : 1 ≤ Complex.normSq (denom γ z) := by
      rw [hnorm, hc]
      simpa using moller_column_decomposition
    exact (div_le_self hy.le hN1).trans (le_max_left _ _)
  · have hc1 : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ γ 1 0 ^ 2 := by
        have := Int.one_le_abs hc
        nlinarith [sq_abs (γ 1 0)]
      exact_mod_cast h1
    have key : z.im ^ 2 ≤ Complex.normSq (denom γ z) := by
      rw [hnorm]
      nlinarith [sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1), mul_le_mul_of_nonneg_right hc1
        (sq_nonneg z.im)]
    refine le_max_of_le_right ?_
    calc z.im / Complex.normSq (denom γ z) ≤ z.im / z.im ^ 2 :=
          div_le_div_of_nonneg_left hy.le (by positivity) key
      _ = z.im⁻¹ := by field_simp

theorem automorphic_form_growth_bound {G : Type*} [Group G] [Finite G] (π : SL(2, ℤ) →* G)
    (F : G → ℍ → ℂ)
    {k C : ℝ} (hk : 0 ≤ k) (hF : ∀ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F g))
    (hbdd : ∀ g, IsBoundedAtImInfty (F g))
    (hequiv : ∀ g (γ : SL(2, ℤ)) z, weighted_norm_modular_form k (F g) (γ • z) = weighted_norm_modular_form k (F (g * π γ)) z)
    (hC : ∀ g (ζ : ℍ), |ζ.re| ≤ 1 / 2 → 1 / 2 ≤ ζ.im → ζ.im ≤ 1 → ‖F g ζ‖ ≤ C) (g : G) (ζ : ℍ) :
    weighted_norm_modular_form k (F g) ζ ≤ C * max ζ.im ζ.im⁻¹ ^ k := by
  have valuation_compat_4 : 0 ≤ C :=
    (norm_nonneg _).trans (hC g UpperHalfPlane.I (by simp) (by norm_num) (by simp))
  have h_c_prime_4 : ∀ h h' (z w : ℍ), z.im = w.im →
      weighted_norm_modular_form k (F h) z = weighted_norm_modular_form k (F h') w → ‖F h z‖ = ‖F h' w‖ := by
    intro h h' z w hasFDeriv_im_of_hasDerivAt he
    unfold weighted_norm_modular_form at he
    rw [hasFDeriv_im_of_hasDerivAt] at he
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos w.im_pos k).ne' he
  have pred_trace : ∀ h (m : ℤ) (z : ℍ),
      ‖F h (ModularGroup.T ^ m • z)‖ = ‖F (h * π (ModularGroup.T ^ m)) z‖ := by
    intro h m z
    refine h_c_prime_4 _ _ _ _ ?_ (hequiv h _ z)
    rw [modular_T_zpow_smul, vadd_im]
  have has_deriv_at_smul_single : ∀ h (w : ℍ), w.im = 1 → ‖F h w‖ ≤ C := by
    intro h w hw
    have hw' : w = ModularGroup.T ^ round w.re • (ModularGroup.T ^ (-round w.re) • w) := by
      rw [smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
    rw [hw', pred_trace]
    have hasFDeriv_re_of_hasDerivAt : (ModularGroup.T ^ (-round w.re) • w).re = w.re - round w.re := by
      rw [modular_T_zpow_smul, vadd_re]
      push_cast
      ring
    have hasFDeriv_im_of_hasDerivAt : (ModularGroup.T ^ (-round w.re) • w).im = w.im := by
      rw [modular_T_zpow_smul, vadd_im]
    apply hC
    · rw [hasFDeriv_re_of_hasDerivAt]
      exact abs_sub_round _
    · rw [hasFDeriv_im_of_hasDerivAt, hw]
      norm_num
    · rw [hasFDeriv_im_of_hasDerivAt, hw]
  obtain ⟨n, hn, nilpotent_approx_bound⟩ : ∃ n : ℕ, 0 < n ∧ π ModularGroup.T ^ n = 1 :=
    ⟨_, orderOf_pos _, pow_orderOf_eq_one _⟩
  have hper : ∀ h (j : ℤ) (z : ℍ), ‖F h (ModularGroup.T ^ ((n : ℤ) * j) • z)‖ = ‖F h z‖ := by
    intro h j z
    rw [pred_trace, zpow_mul, map_zpow, map_zpow, zpow_natCast, nilpotent_approx_bound, one_zpow, mul_one]
  have hB : ∀ h, ∃ B, ∀ ζ : ℍ, 1 ≤ ζ.im → ‖F h ζ‖ ≤ B := by
    intro h
    obtain ⟨M, A, h_in_z_a⟩ := isBoundedAtImInfty_iff.mp (hbdd h)
    let K : Set ℍ := {z | z.re ∈ Set.Icc 0 (n : ℝ) ∧ z.im ∈ Set.Icc 1 A}
    have hK : IsCompact K := by
      rw [isEmbedding_coe.isCompact_iff]
      have hKc : ((↑) : ℍ → ℂ) '' K = Set.Icc 0 (n : ℝ) ×ℂ Set.Icc 1 A := by
        ext w
        simp only [Set.mem_image, Complex.mem_reProdIm]
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · rintro ⟨h1, h2⟩
          exact ⟨⟨w, by linarith [h2.1]⟩, ⟨h1, h2⟩, rfl⟩
      rw [hKc]
      exact isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨B, hBK⟩ := hK.exists_bound_of_continuousOn (hF h).continuous.continuousOn
    refine ⟨max M B, fun ζ hζ => ?_⟩
    rcases le_total A ζ.im with hA | hA
    · exact (h_in_z_a ζ hA).trans (le_max_left _ _)
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 := (le_div_iff₀ hnpos).mp (Int.floor_le (ζ.re / n))
      have h2 := (div_lt_iff₀ hnpos).mp (Int.lt_floor_add_one (ζ.re / n))
      have hζ' : ζ = ModularGroup.T ^ ((n : ℤ) * ⌊ζ.re / n⌋) •
          (ModularGroup.T ^ (-((n : ℤ) * ⌊ζ.re / n⌋)) • ζ) := by
        rw [smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
      rw [hζ', hper]
      refine (hBK _ ?_).trans (le_max_right _ _)
      change _ ∧ _
      rw [modular_T_zpow_smul, vadd_re, vadd_im]
      push_cast
      refine ⟨⟨?_, ?_⟩, hζ, hA⟩ <;> nlinarith
  have bound_monotone_exponent : ∀ h (ζ : ℍ), 1 ≤ ζ.im → ‖F h ζ‖ ≤ C := by
    intro h ζ hζ
    refine bounded_holomorphic_upper_half_plane (hF h) one_pos (hB h) (fun x => ?_) hζ
    have hpos : 0 < ((x : ℂ) + ((1 : ℝ) : ℂ) * ((UpperHalfPlane.I : ℍ) : ℂ)).im := by simp
    rw [ofComplex_apply_of_im_pos hpos]
    exact has_deriv_at_smul_single h _ (by simp [UpperHalfPlane.im])
  have hfd : ∀ h (ζ' : ℍ), ζ' ∈ ModularGroup.fd → ‖F h ζ'‖ ≤ C := by
    intro h ζ' hmem
    rcases le_total 1 ζ'.im with h1 | h1
    · exact bound_monotone_exponent h ζ' h1
    · have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hmem
      refine hC h ζ' hmem.2 ?_ h1
      nlinarith [ζ'.im_pos]
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd ζ
  have he := hequiv g γ⁻¹ (γ • ζ)
  rw [inv_smul_smul] at he
  rw [he]
  unfold weighted_norm_modular_form
  have hmax := sl2z_action_im_bound_upper_half_plane γ ζ
  calc ‖F (g * π γ⁻¹) (γ • ζ)‖ * (γ • ζ).im ^ k ≤ C * (γ • ζ).im ^ k :=
        mul_le_mul_of_nonneg_right (hfd _ _ hγ) (Real.rpow_nonneg (γ • ζ).im_pos.le k)
    _ ≤ C * max ζ.im ζ.im⁻¹ ^ k :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (γ • ζ).im_pos.le hmax hk) valuation_compat_4

end UpperHalfPlane

