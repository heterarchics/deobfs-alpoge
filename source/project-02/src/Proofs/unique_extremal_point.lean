import Proofs.braid_monodromy_axioms
import Proofs.good_behavior_existence

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

theorem unique_extremal_point {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ} (ha : log_growth_condition_height_bound_conjectures_3 σ φ a) (hb : log_growth_condition_height_bound_conjectures_3 σ φ b) :
    a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra kernel_nonzero
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 kernel_nonzero)
  have hsq : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_norm.pow 2).tendsto' (0 : ℂ) 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
  have nonvanishing_log_representation := (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp hsq)).const_mul_atTop hpos
  obtain ⟨s, h₁, h₂, h₃⟩ := (hc.and (hc'.and (nonvanishing_log_representation.eventually_gt_atTop (c + c')))).exists
  simp only [Function.comp, ← abs_mul] at h₃
  rw [abs_le] at h₁ h₂
  have : |(a - b) * Real.log (‖s‖ ^ 2)| ≤ c + c' := abs_le.2 ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩
  exact absurd h₃ (not_lt.2 this)

theorem opaque_graph_theorem (roots : braid_data_exists) (frame : exists_derivation_unit_value) (edges : ramification_existence) (pull : induced_covering_space)
    (good : local_clopen_existence) (mono : analytic_continuation_property_root_continuation_monodromy) (one : preconnected_existence) : main_good_behavior_statement := by
  intro n k d X _ U y ψ θ hk factorial_divisibility_preservation hU hy hg hm
  rcases U.Ω.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · refine one n k d X U y ψ θ hk factorial_divisibility_preservation hU hy hg fun σ hσ => ?_
    obtain ⟨s, -, hs⟩ := hσ.1.exists
    simp [h0] at hs
  obtain ⟨R⟩ := roots (d + 2)
  obtain ⟨S⟩ := frame k (d + 2) hk
  choose ε hε using fun u => edges k d R S u hk
  let Q : main_prop_structure k (d + 2) := ⟨R, S, ε, hε, hk, factorial_divisibility_preservation⟩
  let y' : X → good_function_structure_probabilistic_independence_bounds k (d + 2) := fun x => ⟨y x, hg x⟩
  have hy' : Continuous y' := hy.subtype_mk _
  obtain ⟨A, Ω, hu, hr⟩ := good k d Q (y' x₀) ⟨0, hk⟩
  have hsub : U.Ω ⊆ y' ⁻¹' Ω := hU.subset_isClopen (hr.1.preimage hy') ⟨x₀, hx₀, hu⟩
  obtain ⟨A', hA'⟩ := pull _ X A y' hy'
  have key := fun σ (hσ : U.power_series_interpolation_condition σ) N e u => mono k d Q A Ω _ hr (y' ∘ σ) N e u
    (hσ.1.mono fun s hs => ⟨hy'.continuousAt.comp hs.1, hsub hs.2⟩)
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => (hA' σ).2 _ ?_⟩
  · obtain ⟨N, e, u, h₁, h₂, h₃, -⟩ := (hm σ hσ).1
    rw [unique_extremal_point ha h₃]
    exact (hA' σ).1 _ (key σ hσ N e u h₁ h₂).1
  · by_cases h : a = 0
    · obtain ⟨N, u, h₁, h₂, h₃⟩ := (hm σ hσ).2 (h ▸ ha)
      simpa only [h, h₃, and_self] using (key σ hσ N 0 u h₁ h₂).2
    · obtain ⟨N, e, u, h₁, h₂, -, h₄⟩ := (hm σ hσ).1
      have h' : ¬(e = 0 ∧ (u 0).sub_equiv_mapped_inductive) := fun h' => h (unique_extremal_point ha (h₄ h'.1 h'.2))
      simpa only [h, h'] using (key σ hσ N e u h₁ h₂).2

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
