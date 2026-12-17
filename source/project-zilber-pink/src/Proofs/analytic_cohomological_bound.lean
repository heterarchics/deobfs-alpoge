import Mathlib
import Proofs.analytic_ode_continuation

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

theorem analytic_cohomological_bound_main : iterated_tower_bounds := by
  intro g Γ 𝔥 N h_intro_81 hΓ hN z hz
  set ι : matrix_over g ℝ →ₐ[ℝ] matrix_over g ℂ := Complex.ofRealAm.mapMatrix
  have iota_is_map : ∀ x : matrix_over g ℝ, ι x = x.map ofReal := fun x => rfl
  have hgen : ∀ a ∈ N, ∀ b ∈ p_adic_norm_formula 𝔥,
      a.map (Rat.cast : ℚ → ℂ) * b - b * a.map (Rat.cast : ℚ → ℂ) ∈ 𝔥 := by
    intro a ha b hb
    obtain ⟨s, c, hs, hc⟩ := hN a ha
    rw [hc b]
    exact Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (hΓ γ (hs γ hγ) b hb)
  have h_deformation : ∀ x ∈ real_span_of_rational_set N, ∀ b ∈ p_adic_norm_formula 𝔥, ι x * b - b * ι x ∈ 𝔥 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have hcast : ι (a.map (Rat.cast : ℚ → ℝ)) = a.map (Rat.cast : ℚ → ℂ) := by
        ext i j
        simp [iota_is_map]
      rw [hcast]
      exact hgen a ha
    | zero =>
      intro b _
      simp
    | add x y _ _ hx hy =>
      intro b hb
      rw [map_add, add_mul, mul_add]
      convert add_mem (hx b hb) (hy b hb) using 1
      abel
    | smul r x _ hx =>
      intro b hb
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_of_tower_mem _ r (hx b hb)
  have h_red : ∀ x ∈ real_span_of_rational_set N, ι x ∈ p_adic_norm_formula 𝔥 := by
    intro x hx a ha
    exact h_deformation x hx a fun c hc => h_intro_81 a ha c hc
  rw [← iota_is_map]
  unfold commutator_span at hz
  induction hz using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    rw [map_sub, map_mul, map_mul]
    exact h_deformation x hx _ (h_red y hy)
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [map_add]
    exact add_mem h1 h2
  | smul r _ _ h =>
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ r h

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
