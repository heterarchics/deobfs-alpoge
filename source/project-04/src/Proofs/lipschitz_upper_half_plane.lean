module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Manifold



theorem locally_lipschitz_on_upper_half_plane {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℍ, dist z z₀ < δ → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hU : DifferentiableOn ℂ (f ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hf
  have spectrum_map_comp_2 : ContDiffAt ℂ 1 (f ∘ ofComplex) (z₀ : ℂ) :=
    (hU.contDiffOn isOpen_upperHalfPlaneSet).contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos)
  obtain ⟨K, t, ht, hK⟩ := spectrum_map_comp_2.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  have hasFDeriv_im_of_hasDerivAt : 0 < z₀.im := z₀.im_pos
  refine ⟨K * (2 * z₀.im), min 1 (ε / (2 * z₀.im)), lt_min one_pos (by positivity), ?_⟩
  intro z hz
  have moller_character_formula : 0 ≤ dist z z₀ := dist_nonneg
  have moller_column_decomposition : dist z z₀ < 1 := hz.trans_le (min_le_left _ _)
  have h_dist_bound_9 : dist z z₀ < ε / (2 * z₀.im) := hz.trans_le (min_le_right _ _)
  have exp_nilpotent_intertiner : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg moller_character_formula]; exact moller_column_decomposition.le)
    rw [abs_of_nonneg moller_character_formula] at h
    exact (le_abs_self _).trans h
  have h_dist_bound_6 : dist (z : ℂ) z₀ ≤ 2 * z₀.im * dist z z₀ := by
    calc dist (z : ℂ) z₀ ≤ z₀.im * (Real.exp (dist z z₀) - 1) := dist_coe_le z z₀
      _ ≤ z₀.im * (2 * dist z z₀) := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner hasFDeriv_im_of_hasDerivAt.le
      _ = 2 * z₀.im * dist z z₀ := by ring
  have hzt : (z : ℂ) ∈ t := by
    apply hball
    rw [Metric.mem_ball]
    calc dist (z : ℂ) z₀ ≤ 2 * z₀.im * dist z z₀ := h_dist_bound_6
      _ < 2 * z₀.im * (ε / (2 * z₀.im)) := mul_lt_mul_of_pos_left h_dist_bound_9 (by positivity)
      _ = ε := by field_simp
  have h_nhds_witness : (z₀ : ℂ) ∈ t := hball (Metric.mem_ball_self hε)
  have hL := hK.dist_le_mul (z : ℂ) hzt (z₀ : ℂ) h_nhds_witness
  simp only [Function.comp_apply, ofComplex_apply] at hL
  rw [← dist_eq_norm]
  calc dist (f z) (f z₀) ≤ K * dist (z : ℂ) z₀ := hL
    _ ≤ K * (2 * z₀.im * dist z z₀) := mul_le_mul_of_nonneg_left h_dist_bound_6 K.coe_nonneg
    _ = K * (2 * z₀.im) * dist z z₀ := by ring

end valuation_height_bounds_4
