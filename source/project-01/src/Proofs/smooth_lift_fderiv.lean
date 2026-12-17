import Proofs.spectral_sl2_analytic_2

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.threshold_at_least_one_diophantine_approximation
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)
theorem cont_diff_continuous_linear_map : ContDiff ℝ ∞ (P_monotone_decreasing : (E n →L[ℝ] E n) → _) :=
  (contDiff_id.add (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))).const_smul (1 / 2 : ℝ)
theorem term (ζ : E n →L[ℝ] ℂ) (a : V →L[ℂ] V) : ContDiff ℝ ∞ fun X : E n →L[ℝ] E n => G.e (ζ ∘L P_monotone_decreasing X) * a :=
  ((G.e.contDiff.mul (contDiff_const (c := a))).restrict_scalars ℝ).comp (contDiff_const.clm_comp cont_diff_continuous_linear_map)
theorem cont_diff_G_component_1 : ContDiff ℝ ∞ G.a_component := ContDiff.sum fun _ _ => term G _ _
theorem cont_diff_G_component_2 : ContDiff ℝ ∞ G.b_component := (ContDiff.sum fun _ _ => term G _ _).neg
theorem cont_diff_G_component_3 : ContDiff ℝ ∞ G.term_inv :=
  (G.i.contDiff.sub ((G.i.contDiff.comp (contDiff_id.const_smul Complex.I)).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
theorem fderiv_comp_T_n {W : E n → E n} {y : E n} (h : ContDiffAt ℝ ∞ W y) : ContDiffAt ℝ ∞ (fderiv ℝ W) y := h.fderiv_right (by simp)
theorem well_defined_smooth_coefficients_and_intertwining {X Y : E n →L[ℝ] E n} (h : P_monotone_decreasing X = P_monotone_decreasing Y) : G.a_component X = G.a_component Y ∧ G.b_component X = G.b_component Y := by
  unfold clifford_module_structure.a_component clifford_module_structure.b_component
  rw [h]
  exact ⟨rfl, rfl⟩
theorem well_defined_ae {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.b_evaluation f y = G.b_evaluation f' y := by
  unfold clifford_module_structure.b_evaluation power_basis_from_adjoin
  rw [h.fderiv_eq]
end ideal_saturation_main_theorems.spectral_sl2_analytic.threshold_at_least_one_diophantine_approximation
