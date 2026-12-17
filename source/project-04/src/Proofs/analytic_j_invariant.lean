module
public import Proofs.torsion_bound_weierstrass
public import Proofs.eisenstein_analytic_order

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open UpperHalfPlane Filter

theorem analytic_factorization_j_invariant {f : ℂ → ℂ} {τ : ℍ} (hf : AnalyticAt ℂ f τ)
    (h0 : modular_j_invariant_ratio τ ≠ 0) (h_1728_ne_zero : modular_j_invariant_ratio τ ≠ 1728) (e : ℕ) (he : (e : ℕ∞) ≤ analyticOrderAt f τ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H τ ∧
      (∀ᶠ z in nhds (τ : ℂ), f z = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ) ^ e * H z) ∧
      (analyticOrderAt f τ = e → H τ ≠ 0) := by
  set u : ℂ → ℂ := fun z => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ with h_u_exists_2
  have hu1 : analyticOrderAt u τ = 1 := by
    simpa [h0, h_1728_ne_zero] using j_invariant_ramification_order_valuation_height_bounds_5_3 τ
  have hua : AnalyticAt ℂ u τ := (analyticOrderAt_ne_zero.1 (by rw [hu1]; exact one_ne_zero)).1
  obtain ⟨v, hva, cons_le_sum_pairs, hvu⟩ := (hua.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast hu1)
  by_cases htop : analyticOrderAt f τ = ⊤
  · refine ⟨0, analyticAt_const, ?_, fun h => absurd (htop.symm.trans h) (ENat.top_ne_natCast e)⟩
    filter_upwards [analyticOrderAt_eq_top.1 htop] with z hz
    simp [hz]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    have val_transform_under_rational_map : e ≤ k := by exact_mod_cast (hk ▸ he)
    obtain ⟨g, hga, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast (n := k)).1 hk.symm
    have hvc : ContinuousAt v τ := hva.continuousAt
    have h_v_ne_zero_3 : ∀ᶠ z in nhds (τ : ℂ), v z ≠ 0 := hvc.eventually_ne cons_le_sum_pairs
    refine ⟨fun z => (z - τ) ^ (k - e) * g z / v z ^ e, ?_, ?_, ?_⟩
    · exact (((analyticAt_id.sub analyticAt_const).pow _).mul hga).div (hva.pow e)
        (pow_ne_zero e cons_le_sum_pairs)
    · filter_upwards [hfg, hvu, h_v_ne_zero_3] with z hfz u_ne_zero_3 h_val_bound_7
      have h_j_ratio_factorization : modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ = (z - τ) * v z := by
        simpa [h_u_exists_2] using u_ne_zero_3
      rw [hfz, h_j_ratio_factorization, smul_eq_mul, mul_pow]
      have hk' : k = e + (k - e) := (Nat.add_sub_cancel' val_transform_under_rational_map).symm
      conv_lhs => rw [hk', pow_add]
      field_simp
    · intro hfe
      have k_eq_e : k = e := by exact_mod_cast hk.trans hfe
      subst k_eq_e
      simp [hg0, cons_le_sum_pairs]

end valuation_height_bounds_4.entropy_structure
