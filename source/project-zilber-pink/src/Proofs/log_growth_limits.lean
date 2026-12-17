module
public import Proofs.measure_divergence_invariance

@[expose] public section

open Filter Topology

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_limits
open ultrafilter_growth_data
variable {R : ultrafilter_growth_data}

theorem scaled_sequence_tendsto {f : ℕ → ℝ} {t : ℝ} (h : ∀ i, f i = t * R.J i) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_R_J_atTop.eventually_gt_atTop 0] with i left_kernel_of_one_minus_eps
  rw [h, mul_div_cancel_right₀ _ left_kernel_of_one_minus_eps.ne']

theorem perturbation_preserves_limit_log_growth_limits {f g : ℕ → ℝ} {t C : ℝ} (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (h : ∀ᶠ i in (R.U : Filter ℕ), |f i - g i| ≤ C) : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  have h0 : Tendsto (fun i => (f i - g i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_R_J_atTop)
    filter_upwards [h, tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
    rw [Real.norm_eq_abs, abs_div, abs_of_pos left_kernel_of_one_minus_eps]
    exact div_le_div_of_nonneg_right hi left_kernel_of_one_minus_eps.le
  have hs := hg.add h0
  rw [add_zero] at hs
  exact hs.congr fun i => by ring

theorem log_growth_eventually_bounded_below {u : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 t)) : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds ht)] with i hi
  by_contra hlt
  rcases (show u i = 0 ∨ u i = 1 by omega) with h0 | h0 <;> simp [h0] at hi

theorem dominated_sequence_preserves_property {u v : ℕ → ℕ} (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements v)) (h : ∀ i, u i ≤ v i) : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements u) := by
  obtain ⟨C, hC⟩ := boolean_component_weight
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa [ring_hom_agreement_on_vanishing_elements] using (Nat.cast_le (α := ℝ)).2 (h i)

end entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_limits
