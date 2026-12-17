module
public import Proofs.weierstrass_curve_data
public import Proofs.valuation_growth_transfer_2
public import Proofs.weierstrass_polynomial_valuation

@[expose] public section

namespace valuation_height_bounds_3

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma lifted_value_nonzero (c : Option (ZMod p)) : zmod_pair_selector p c ≠ 0 := by
  intro h
  cases c with
  | none =>
    have h1 := congrFun h 1
    simp [zmod_pair_selector] at h1
  | some t =>
    have h0 := congrFun h 0
    simp [zmod_pair_selector] at h0

private lemma scalar_multiple_nonzero_mod_p {a : Fin 2 → ZMod p} (ha : a ≠ 0) {k : ℕ}
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  have hkp : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.le_of_dvd (by omega) hd).not_gt hk.2
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
  exact smul_ne_zero hkp ha

theorem supersingular_bound (hD : height_one_spectrum_weierstrass_data p v P u W e ρ)
    (h : ∃ σ ∈ decomposition_group_at_height_one F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0) :
    (p : ℤ) + 1 ≤ 12 * valuation_log_at v (p : F) := by
  classical
  obtain ⟨σ, hσ, -, c, hc0, hc1, norm_inv_two_complex_le_one, h_derivation_in⟩ := h
  have existence_of_differentiable_determinant_function := valuation_all_nonzero_under_growth hD.good e hD.injective c hc0 hc1 norm_inv_two_complex_le_one
    (fun a ha => by rw [← h_derivation_in a]; exact (hσ _ ha).1)
  have hneg : ∀ c' : Option (ZMod p), valuation_log_at v (ρ c') ≤ -1 := by
    intro c'
    have hx : ∀ k ∈ Finset.Ico 1 p,
        1 < P.valuation L ((k • e (zmod_pair_selector p c')).xRep 0) := by
      intro k hk
      have kernel_nonzero : e (k • zmod_pair_selector p c') ≠ 0 := by
        rw [← map_zero e]
        exact hD.injective.ne (scalar_multiple_nonzero_mod_p (lifted_value_nonzero c') hk)
      rw [← map_nsmul]
      rcases existence_of_differentiable_determinant_function _ (scalar_multiple_nonzero_mod_p (lifted_value_nonzero c') hk) with h0 | h1
      · exact absurd h0 kernel_nonzero
      · exact h1
    have hp1 : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.2 ⟨le_rfl, (Fact.out : p.Prime).one_lt⟩
    have complex_sign_to_zmod2 : 1 < P.valuation L (algebraMap F L (ρ c')) := by
      rw [hD.ratio, division_polynomial_valuation_exact_large hD.good hx,
        Finset.one_lt_prod_iff_of_one_le (fun k hk => one_le_pow_of_one_le' (hx k hk).le 6)]
      exact ⟨1, hp1, one_lt_pow' (hx 1 hp1) (by norm_num)⟩
    have hP : valuation_log_at P (algebraMap F L (ρ c')) < 0 := by
      have h0 : (0 : ℤ) < WithZero.log (P.valuation L (algebraMap F L (ρ c'))) :=
        WithZero.lt_log_of_exp_lt (by simpa using complex_sign_to_zmod2)
      simp only [valuation_log_at]
      omega
    rw [hD.local_height_multiplicativity_under_base_change] at hP
    have := neg_of_mul_neg_right hP (Int.natCast_nonneg _)
    omega
  have hsum : ∑ c' : Option (ZMod p), valuation_log_at v (ρ c') ≤ ∑ _c' : Option (ZMod p), (-1 : ℤ) :=
    Finset.sum_le_sum fun c' _ => hneg c'
  rw [hD.deficiency_sum, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card] at hsum
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_neg, mul_one] at hsum
  omega

end valuation_height_bounds_3
