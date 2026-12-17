module
public import Proofs.gamma0_congruence_membership
public import Proofs.coprime_residue_extension
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace valuation_height_bounds_4

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem modular_form_norm_inequality {M : ℕ} (hM : 1 ≤ M) (f : ℍ → ℂ)
    (hf : ∀ γ ∈ Gamma0 M, f ∣[(2 : ℤ)] γ = f) (S : Set SL(2, ℤ))
    (hS : ∀ c d : ℤ, IsCoprime c d → ∃ γ ∈ S, γ 1 0 = c ∧ γ 1 1 = d)
    (σ : SL(2, ℤ) ⧸ Gamma0 M) (τ : ℍ)
    (hτ : ∀ c d : ℤ, ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧
      v.1 ≡ c [ZMOD M] ∧ v.2 ≡ d [ZMOD M] ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im) :
    (M.totient * (2 * M) : ℝ≥0∞) * ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2 ≤
      ∑' p : ℕ × S, {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
          ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ := by
  classical
  set x := ‖(f ∣[(2 : ℤ)] (σ.out)⁻¹) τ‖ₑ ^ 2
  have hcd : IsCoprime (((σ.out)⁻¹ : SL(2, ℤ)) 1 0) (((σ.out)⁻¹ : SL(2, ℤ)) 1 1) :=
    Matrix.SpecialLinearGroup.isCoprime_row _ 1
  obtain ⟨T, hTcard, hT⟩ := coprime_residue_class_extension (n := 2 * M) hM hcd
    (fun v => v ≠ 0 ∧ ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im)
    (fun c d => by
      obtain ⟨s, hs, integrality_under_hasse_derivative_property⟩ := hτ c d
      exact ⟨s, hs, fun v boolean_component_weight => by
        obtain ⟨h0, h1, h2, h3⟩ := integrality_under_hasse_derivative_property v boolean_component_weight
        exact ⟨⟨h0, h3⟩, h1, h2⟩⟩)
  choose h_gamma_witness_2 h_gamma_exists_3 h_diag_bound h_gamma_bound_3 using hS
  have pow_g_plus_one_pos : ∀ v ∈ T, 0 < Int.gcd v.1 v.2 := by
    intro v boolean_component_weight
    rw [Int.gcd_pos_iff]
    by_contra h
    push Not at h
    exact (hT v boolean_component_weight).1.1 (Prod.ext h.1 h.2)
  have hcop : ∀ v ∈ T, IsCoprime (v.1 / Int.gcd v.1 v.2) (v.2 / Int.gcd v.1 v.2) := fun v boolean_component_weight =>
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (pow_g_plus_one_pos v boolean_component_weight))
  let F : ℕ × S → ℝ≥0∞ := fun p => {τ' : ℍ | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}.indicator
        (fun τ' => ‖(f ∣[(2 : ℤ)] (p.2 : SL(2, ℤ))) τ'‖ₑ ^ 2) τ
  let ι : T → ℕ × S := fun v =>
    (Int.gcd v.1.1 v.1.2 - 1, ⟨h_gamma_witness_2 _ _ (hcop v.1 v.2), h_gamma_exists_3 _ _ _⟩)
  have hmul : ∀ v ∈ T, ((Int.gcd v.1 v.2 : ℤ) * (v.1 / Int.gcd v.1 v.2) = v.1) ∧
      ((Int.gcd v.1 v.2 : ℤ) * (v.2 / Int.gcd v.1 v.2) = v.2) := fun v _ =>
    ⟨Int.mul_ediv_cancel' (Int.gcd_dvd_left ..), Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)⟩
  have hι : Function.Injective ι := by
    rintro ⟨v, boolean_component_weight⟩ ⟨w, hw⟩ h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hg, hγ⟩ := h
    have hg' : Int.gcd v.1 v.2 = Int.gcd w.1 w.2 := by
      have := pow_g_plus_one_pos v boolean_component_weight; have := pow_g_plus_one_pos w hw; omega
    have e0 := h_diag_bound _ _ (hcop v boolean_component_weight); have e1 := h_gamma_bound_3 _ _ (hcop v boolean_component_weight)
    rw [hγ] at e0 e1
    rw [h_diag_bound, hg'] at e0; rw [h_gamma_bound_3, hg'] at e1
    ext
    · rw [← (hmul v boolean_component_weight).1, ← (hmul w hw).1, hg', e0]
    · rw [← (hmul v boolean_component_weight).2, ← (hmul w hw).2, hg', e1]
  have log_height_bound : ∀ v : T, F (ι v) = x := by
    rintro ⟨v, boolean_component_weight⟩
    set γ := h_gamma_witness_2 _ _ (hcop v boolean_component_weight) with h_gcd_def
    have h_cov_result : ((ι ⟨v, boolean_component_weight⟩).2 : SL(2, ℤ)) = γ := rfl
    have gcd_minus_one : (ι ⟨v, boolean_component_weight⟩).1 = Int.gcd v.1 v.2 - 1 := rfl
    obtain ⟨⟨cons_le_sum_pairs, h_v_tau_zero⟩, u, hu, hu0, hu1⟩ := hT v boolean_component_weight
    have hmem : γ * σ.out ∈ Gamma0 M := by
      refine gamma0_membership_from_congruence (g := Int.gcd v.1 v.2) hu ?_ ?_
      · rw [h_gcd_def, h_diag_bound, (hmul v boolean_component_weight).1]; exact hu0
      · rw [h_gcd_def, h_gamma_bound_3, (hmul v boolean_component_weight).2]; exact hu1
    have main_bound_applied : (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ :=
      (QuotientGroup.eq.2 (by rw [inv_inv]; exact hmem)).trans (QuotientGroup.out_eq' σ)
    have h_discriminant_div : f ∣[(2 : ℤ)] γ = f ∣[(2 : ℤ)] (σ.out)⁻¹ := by
      conv_lhs => rw [show γ = γ * σ.out * (σ.out)⁻¹ by group]
      rw [SlashAction.slash_mul, hf _ hmem]
    have h_valuation_bound : ((Int.gcd v.1 v.2 : ℕ) : ℝ) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ (γ • τ).im := by
      have hd : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
      have e1 : (v.1 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.1 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v boolean_component_weight).1.symm
      have e2 : (v.2 : ℂ) = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * ((v.2 / (Int.gcd v.1 v.2 : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (hmul v boolean_component_weight).2.symm
      have h_val_lt_one_5 : (v.1 : ℂ) * τ + v.2 = ((Int.gcd v.1 v.2 : ℕ) : ℂ) * UpperHalfPlane.denom γ τ := by
        rw [ModularGroup.denom_apply, h_gcd_def, h_diag_bound, h_gamma_bound_3, e1, e2]
        ring
      rw [h_val_lt_one_5, norm_mul, mul_pow, Complex.norm_natCast, ← Complex.normSq_eq_norm_sq] at h_v_tau_zero
      rw [ModularGroup.im_smul_eq_div_normSq,
        div_le_div_iff₀ (by have := pow_g_plus_one_pos v boolean_component_weight; positivity) (Complex.normSq_pos.2 hd)]
      linarith
    simp only [F]
    rw [h_cov_result, gcd_minus_one, Set.indicator_of_mem, h_discriminant_div]
    refine ⟨main_bound_applied, ?_⟩
    have h1 : ((Int.gcd v.1 v.2 - 1 : ℕ) : ℝ) + 1 = ((Int.gcd v.1 v.2 : ℕ) : ℝ) := by
      have := pow_g_plus_one_pos v boolean_component_weight
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [h1]; exact h_valuation_bound
  calc (M.totient * (2 * M) : ℝ≥0∞) * x ≤ (T.card : ℝ≥0∞) * x := by
        gcongr; exact_mod_cast hTcard
    _ = ∑' v : T, F (ι v) := by
        rw [tsum_fintype, Finset.sum_congr rfl fun v _ => log_height_bound v]; simp
    _ ≤ ∑' p, F p := ENNReal.tsum_comp_le_tsum_of_injective hι F

end valuation_height_bounds_4
