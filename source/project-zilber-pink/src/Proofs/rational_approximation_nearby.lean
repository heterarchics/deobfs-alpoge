module
public import Proofs.galois_field_data_construction
public import Proofs.approximation_within_radius
import Proofs.riemann_sum_norm_bounds
import Proofs.sup_convolution_approximation
import Proofs.step_function_degree_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rational_approximation_nearby (w : main_construction_data_additive_combinatorics_sieve L) {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ u, w.finite_step_range_condition u ∧ step_function_periodic_bounded u δ R' ∧ w.conductor_sum u ≤ B ∧ dist u y ≤ 2 * δ ∧ |u.step_mean| ≤ 2 * δ ∧
      approximates_within_radius (2 * δ) u y := by
  have hm : lift_sum_formula (w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact w.W.mass
  obtain ⟨θ, ⟨h_siegel_exists, h_delta_in_prime⟩, hD⟩ := w.exists_depth_n_exact_extension h.fin hδ
  have reduce_polynomial_identity_to_S : ∀ a, ((y.quantize_step δ θ hδ).translate_step (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨h_compatibility, fiber_finite⟩ := h.fin
  obtain ⟨hyT, h_choose_5⟩ := h.range
  have hdist : dist ((y.quantize_step δ θ hδ).translate_step (-θ)) y ≤ 2 * δ := by
    have hr := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at hr
    calc dist ((y.quantize_step δ θ hδ).translate_step (-θ)) y
        ≤ dist ((y.quantize_step δ θ hδ).translate_step (-θ)) (y.quantize_step δ θ hδ) + dist (y.quantize_step δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.quantize_step δ θ hδ) := by
          rw [step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 hm, dist_comm (y.quantize_step δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg h_siegel_exists]
          exact add_le_add h_delta_in_prime.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.quantize_step δ θ hδ).translate_step (-θ), ⟨h_compatibility.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (reduce_polynomial_identity_to_S a).symm⟩
  · rw [reduce_polynomial_identity_to_S a]
    exact fiber_finite _
  · rw [reduce_polynomial_identity_to_S a, reduce_polynomial_identity_to_S (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [reduce_polynomial_identity_to_S]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [reduce_polynomial_identity_to_S]
    exact h_choose_5 _ (by linarith [hlo a])
  · have e := w.measure_scales_under_smul 1 (-θ) (y.quantize_step δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hmn := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm ((y.quantize_step δ θ hδ).translate_step (-θ)) y
    rw [h.mean, sub_zero] at hmn
    exact hmn.trans hdist
  · intro a
    rw [reduce_polynomial_identity_to_S a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
