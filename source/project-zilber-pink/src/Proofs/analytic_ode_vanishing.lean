module

public import Mathlib

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

theorem analytic_ode_vanishing_additive_combinatorics_sieve {f V : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hV : ContinuousAt V ρ) (h0 : f ρ = 0)
    (h_basis_4 : ∀ᶠ z in 𝓝 ρ, deriv f z = -(V z * f z)) :
    ∀ᶠ z in 𝓝 ρ, f z = 0 := by
  by_contra kernel_nonzero
  obtain ⟨n, g, hg, w_rho_exists, hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr kernel_nonzero
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := hfg.self_of_nhds
    rw [pow_zero, one_smul] at h1
    exact w_rho_exists (h1 ▸ h0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hfg' : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m + 1) * g z :=
    hfg.mono fun z hz => by rw [hz, smul_eq_mul]
  have hk : ∀ᶠ z in 𝓝[≠] ρ,
      ((m : ℂ) + 1) * g z + (z - ρ) * (deriv g z + V z * g z) = 0 := by
    have homogeneous_form_eval_diophantine_approximation_main_2 := hfg'.deriv.and (h_basis_4.and (hfg'.and hg.eventually_analyticAt))
    filter_upwards [nhdsWithin_le_nhds homogeneous_form_eval_diophantine_approximation_main_2, self_mem_nhdsWithin] with z hz hzρ
    obtain ⟨det_nonzero, hz_witness, hfz, h_cond⟩ := hz
    have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    have hD := ((((hasDerivAt_id' z).sub_const ρ).pow (m + 1)).mul
      h_cond.differentiableAt.hasDerivAt).deriv
    have equiv_preserves_unit_coordinate := det_nonzero.trans hD
    simp only [Nat.add_sub_cancel, mul_one, Pi.pow_apply] at equiv_preserves_unit_coordinate
    push_cast at equiv_preserves_unit_coordinate
    apply mul_left_cancel₀ (pow_ne_zero m hzρ')
    linear_combination -equiv_preserves_unit_coordinate + hz_witness - V z * hfz
  have orthogonality_condition : ContinuousAt
      (fun z => ((m : ℂ) + 1) * g z + (z - ρ) * (deriv g z + V z * g z)) ρ :=
    (continuousAt_const.mul hg.continuousAt).add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.add (hV.mul hg.continuousAt)))
  have hlim := tendsto_nhds_unique (orthogonality_condition.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hk.mono fun z hz => hz.symm))
  simp only [sub_self, zero_mul, add_zero] at hlim
  rcases mul_eq_zero.mp hlim with h1 | h1
  · exact Nat.cast_add_one_ne_zero m h1
  · exact w_rho_exists h1

end additive_combinatorics_sieve
