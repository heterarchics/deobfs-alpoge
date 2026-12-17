module
public import Proofs.lattice_contraction_root

@[expose] public section

namespace valuation_height_bounds_3

theorem ring_aut_of_lattice_is_scalar_mult {L₁ L₂ : PeriodPair} {ω : ℂ} {β₀ : ℂ}
    (hβ₀ : β₀ ∈ cocycle_hom_subgroup L₁ L₂)
    (h_beta_nonzero : β₀ ≠ 0) {N : ℕ} (hN : 0 < N)
    (h_ratio_in_oval : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀)
    (τ : ℂ ≃+* ℂ) (weight_extension_exists : τ ω = ω)
    (h_tau_map : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β ∈ cocycle_hom_subgroup L₁ L₂)
    (h_base_tag_mem : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ.symm β ∈ cocycle_hom_subgroup L₁ L₂) :
    ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β = u * β := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = τ β₀ / β₀ := ⟨_, rfl⟩
  have tau_ne_zero_2 : τ β₀ ≠ 0 := fun h => h_beta_nonzero (τ.injective (h.trans (map_zero τ).symm))
  have hu0 : u ≠ 0 := hu ▸ div_ne_zero tau_ne_zero_2 h_beta_nonzero
  have tau_ne_zero : τ β₀ = u * β₀ := by rw [hu, div_mul_cancel₀ _ h_beta_nonzero]
  have h_tau_fixed_2 : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β = u * β := by
    intro β hβ
    obtain ⟨a, b, hab⟩ := h_ratio_in_oval β hβ
    have h1 := congrArg τ hab
    simp only [map_mul, map_add, map_natCast, map_intCast, weight_extension_exists, tau_ne_zero] at h1
    have valuation_bound_submodule_2 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    apply mul_left_cancel₀ valuation_bound_submodule_2
    linear_combination h1 - u * hab
  have h_subgroup_closed : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, u * β ∈ cocycle_hom_subgroup L₁ L₂ := fun β hβ =>
    h_tau_fixed_2 β hβ ▸ h_tau_map β hβ
  have term_ondoai : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, u⁻¹ * β ∈ cocycle_hom_subgroup L₁ L₂ := by
    intro β hβ
    have hγ := h_base_tag_mem β hβ
    have h1 : β = u * τ.symm β := by rw [← h_tau_fixed_2 _ hγ, RingEquiv.apply_symm_apply]
    have h2 : u⁻¹ * β = τ.symm β := by
      rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hu0]
      exact h1.symm
    rw [h2]
    exact hγ
  have hnorm : ‖u‖ = 1 := by
    rcases lt_trichotomy ‖u‖ 1 with h | h | h
    · exact absurd (contraction_implies_zero h_subgroup_closed h hβ₀ h_beta_nonzero) hu0
    · exact h
    · have h' : ‖u⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h
      exact absurd (contraction_implies_zero term_ondoai h' hβ₀ h_beta_nonzero) (inv_ne_zero hu0)
  have hconj : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hs : u + u⁻¹ = ((2 * u.re : ℝ) : ℂ) := by rw [hconj, Complex.add_conj]
  have h_exp_bound_13 : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, (u + u⁻¹) * β ∈ cocycle_hom_subgroup L₁ L₂ := fun β hβ => by
    rw [add_mul]
    exact add_mem (h_subgroup_closed β hβ) (term_ondoai β hβ)
  obtain ⟨m, hasFDeriv_re_of_hasDerivAt⟩ : ∃ m : ℤ, 2 * u.re = m := by
    refine ⟨round (2 * u.re), ?_⟩
    have hc : ∀ β ∈ cocycle_hom_subgroup L₁ L₂,
        ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β ∈ cocycle_hom_subgroup L₁ L₂ := by
      intro β hβ
      have h1 : ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β
          = (u + u⁻¹) * β - round (2 * u.re) • β := by
        rw [hs, zsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      exact sub_mem (h_exp_bound_13 β hβ) (zsmul_mem hβ _)
    have hc1 : ‖((2 * u.re - round (2 * u.re) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_round (2 * u.re)
      linarith
    have h0 := Complex.ofReal_eq_zero.1 (contraction_implies_zero hc hc1 hβ₀ h_beta_nonzero)
    linarith
  have exponential_inverse_for_level_two : |(m : ℝ)| ≤ 2 := by
    rw [← hasFDeriv_re_of_hasDerivAt, abs_mul, abs_two]
    have := Complex.abs_re_le_norm u
    rw [hnorm] at this
    linarith
  have hlo : -2 ≤ m := by
    have := (abs_le.1 exponential_inverse_for_level_two).1
    exact_mod_cast this
  have hhi : m ≤ 2 := by
    have := (abs_le.1 exponential_inverse_for_level_two).2
    exact_mod_cast this
  have vec_dot_prop : u ^ 2 - (m : ℂ) * u + 1 = 0 := by
    have hs' : u + u⁻¹ = (m : ℂ) := by
      rw [hs, hasFDeriv_re_of_hasDerivAt]
      push_cast
      rfl
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    linear_combination u * hs' - h1
  refine ⟨u, ?_, h_tau_fixed_2⟩
  interval_cases m
  · push_cast at vec_dot_prop
    have h1 : u + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination vec_dot_prop)
    rw [eq_neg_of_add_eq_zero_left h1]
    norm_num
  · push_cast at vec_dot_prop
    linear_combination (u - 1) * (u ^ 3 + 1) * (u ^ 6 + 1) * vec_dot_prop
  · push_cast at vec_dot_prop
    linear_combination (u ^ 10 - u ^ 8 + u ^ 6 - u ^ 4 + u ^ 2 - 1) * vec_dot_prop
  · push_cast at vec_dot_prop
    linear_combination (u + 1) * (u ^ 3 - 1) * (u ^ 6 + 1) * vec_dot_prop
  · push_cast at vec_dot_prop
    have h1 : u - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination vec_dot_prop)
    rw [sub_eq_zero.1 h1]
    norm_num

end valuation_height_bounds_3
