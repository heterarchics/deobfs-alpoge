import Proofs.valuation_deriv_axioms

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open IntermediateField
open scoped NNReal

namespace valuation_bounds_and_derivations

theorem neg_one_power_gt_one {x : ℝ≥0} (h : neg_log x = -1) : 1 < x := by
  by_contra hx
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast not_lt.mp hx)
  unfold neg_log at h
  linarith

theorem one_power_lt_one {x : ℝ≥0} (h : neg_log x = 1) : x < 1 := by
  by_contra hx
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp hx : (1 : ℝ) ≤ x)
  unfold neg_log at h
  linarith

theorem valuation_inv_reduced_basis_valuation (x : ℝ≥0) : neg_log x⁻¹ = -neg_log x := by
  simp [neg_log, Real.log_inv]

theorem derivation_lift_exists (cl : conjecture_bundle_reduced_basis_valuation) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (ht : transcendental_extension_setup L t) :
    ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ d t = 1 := by
  have := ht.char
  have : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have := ht.alg
  let x : L⟮t⟯ := ⟨t, mem_adjoin_simple_self L t⟩
  have hx : Transcendental L x := fun h => ht.trans (h.algHom (IsScalarTower.toAlgHom L L⟮t⟯ Ω))
  have htop : adjoin L {x} = ⊤ := by
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
  obtain ⟨A, hA, hAx⟩ := cl.transcendental_reduced_basis L L⟮t⟯ x hx htop 0 1
  obtain ⟨d, hd, -⟩ := cl.unique_derivation_ext L⟮t⟯ Ω A
  refine ⟨d, fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, hA]
    simp
  · have := hd x
    rw [hAx, map_one] at this
    exact this

theorem b_algebraMap_le_one {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (b : ring_hom_data L t) (c : L) :
    b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end valuation_bounds_and_derivations

open valuation_bounds_and_derivations in
theorem main_result_chart_compatibility : prop_def_3 := by
  intro cl ld L Ω _ _ _ t ht
  obtain ⟨d, tower_degree_lower_bound, hdt⟩ := derivation_lift_exists cl ht
  refine ⟨d, tower_degree_lower_bound, fun b => ?_⟩
  rcases b.2.2 with hinf | ⟨c₀, hc₀⟩
  · have hbt := neg_one_power_gt_one hinf
    have height_of_finite_family_nonneg : t ≠ 0 := fun h => by simp [h] at hbt
    have hbu : b.1 t⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hbt
    have h_dual_deriv_3 : ((-t) • d) t⁻¹ = t⁻¹ := by
      rw [Derivation.smul_apply, Derivation.leibniz_inv, hdt, smul_eq_mul, smul_eq_mul]
      field_simp
    have h_log_cubed_eq_5 : neg_log (b.1 t⁻¹) = 1 := by
      rw [map_inv₀, valuation_inv_reduced_basis_valuation, hinf]
      norm_num
    obtain ⟨nonvanishing_log_representation, hres⟩ := ld L Ω t ht b ((-t) • d) t⁻¹ (fun c => ⟨0, by simp [tower_degree_lower_bound]⟩)
      (inv_ne_zero height_of_finite_family_nonneg) hbu (by rw [h_dual_deriv_3])
    refine ⟨-t, nonvanishing_log_representation, fun c hc => ?_, fun τ ρ h => ⟨fun _ => h, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [tower_degree_lower_bound]) h_dual_deriv_3 c hc
      refine ⟨ρ, by rw [h1, h_log_cubed_eq_5, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · rw [Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (b_algebraMap_le_one b c) hbt), hinf] at hc
      norm_num at hc
  · have hbu := one_power_lt_one hc₀
    have hu0 : t - algebraMap L Ω c₀ ≠ 0 := fun h => by simp [h, neg_log] at hc₀
    have h_dual_deriv_3 : ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀) = t - algebraMap L Ω c₀ := by
      rw [Derivation.smul_apply, map_sub, hdt, tower_degree_lower_bound, sub_zero, smul_eq_mul, mul_one]
    obtain ⟨nonvanishing_log_representation, hres⟩ := ld L Ω t ht b ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀)
      (fun c => ⟨0, by simp [tower_degree_lower_bound]⟩) hu0 hbu (by rw [h_dual_deriv_3])
    refine ⟨t - algebraMap L Ω c₀, nonvanishing_log_representation, fun c hc => ?_, fun τ ρ h => ⟨fun hinf => ?_, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [tower_degree_lower_bound]) h_dual_deriv_3 c hc
      refine ⟨ρ, by rw [h1, hc₀, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · have hle : b.1 t ≤ 1 := by
        calc b.1 t = b.1 ((t - algebraMap L Ω c₀) + algebraMap L Ω c₀) := by rw [sub_add_cancel]
          _ ≤ max (b.1 (t - algebraMap L Ω c₀)) (b.1 (algebraMap L Ω c₀)) := Valuation.map_add _ _ _
          _ ≤ 1 := max_le hbu.le (b_algebraMap_le_one b c₀)
      exact absurd (neg_one_power_gt_one hinf) (not_lt.mpr hle)
    · by_cases hcc : c = c₀
      · subst hcc
        exact h
      · exfalso
        have kernel_nonzero : c₀ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcc)
        have hsplit : t - algebraMap L Ω c = (t - algebraMap L Ω c₀) + algebraMap L Ω (c₀ - c) := by
          rw [map_sub]
          ring
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [b.2.1 _ kernel_nonzero]; exact hbu), b.2.1 _ kernel_nonzero] at hc
        simp [neg_log] at hc

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
