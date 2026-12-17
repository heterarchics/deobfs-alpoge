module
public import Proofs.sieve_truncated_sequence
import Proofs.step_factorization_order
import Proofs.riemann_sum_norm_bounds
import Proofs.sup_convolution_approximation
import Proofs.step_function_degree_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def approximates_within_radius {L : Type*} [valued_complete_lattice L] (r : ℝ) (x y : step_function_structure_entropy_decomposition_determinant L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [valued_complete_lattice L]

theorem approximates_within_radius.symm {r : ℝ} {x y : step_function_structure_entropy_decomposition_determinant L} (h : approximates_within_radius r x y) : approximates_within_radius r y x := by
  intro a
  refine ⟨?_, ?_⟩
  · simpa using (h (a + r)).2
  · simpa using (h (a - r)).1

theorem approximates_within_radius.trans {r r' : ℝ} {x y z : step_function_structure_entropy_decomposition_determinant L} (h : approximates_within_radius r x y) (h' : approximates_within_radius r' y z) : approximates_within_radius (r + r') x z := by
  intro a
  refine ⟨?_, ?_⟩
  · calc z.step (a + (r + r')) = z.step (a + r + r') := by rw [add_assoc]
      _ ≤ y.step (a + r) := (h' (a + r)).1
      _ ≤ x.step a := (h a).1
  · calc x.step a ≤ y.step (a - r) := (h a).2
      _ ≤ z.step (a - r - r') := (h' (a - r)).2
      _ = z.step (a - (r + r')) := by rw [sub_add_eq_sub_sub]

theorem approximates_within_radius.mono {r r' : ℝ} {x y : step_function_structure_entropy_decomposition_determinant L} (h : approximates_within_radius r x y) (hr : r ≤ r') : approximates_within_radius r' x y := by
  intro a
  exact ⟨le_trans (y.anti (by linarith)) (h a).1, le_trans (h a).2 (y.anti (by linarith))⟩

theorem approximates_within_radius.smul_step_eq_apply {r : ℝ} {x y : step_function_structure_entropy_decomposition_determinant L} (h : approximates_within_radius r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht]
  exact h (a / t)

end Lat

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

theorem rational_approximation_nearby {C : ℝ} (hA : d.good_curve_structure C) {y : A.M.F} {R B : ℝ} (h : IsRat d y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.finite_step_range_condition w ∧ step_function_periodic_bounded w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.step_mean| ≤ 2 * δ ∧ approximates_within_radius (2 * δ) w y := by
  obtain ⟨θ, ⟨h_siegel_exists, h_delta_in_prime⟩, hD⟩ := d.exists_depth_n_exact_extension h.fin hδ
  have h_delta_prime_bound : δ ≠ 0 := hδ.ne'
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
    rw [submodule_index_one, Real.sqrt_one, mul_one] at hr
    calc dist ((y.quantize_step δ θ hδ).translate_step (-θ)) y
        ≤ dist ((y.quantize_step δ θ hδ).translate_step (-θ)) (y.quantize_step δ θ hδ) + dist (y.quantize_step δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.quantize_step δ θ hδ) := by
          rw [step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 (submodule_index_one A), dist_comm (y.quantize_step δ θ hδ) y]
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
  · have e := d.D_smul_eq 1 (-θ) (y.quantize_step δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hm := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist (submodule_index_one A) ((y.quantize_step δ θ hδ).translate_step (-θ)) y
    rw [h.mean, sub_zero] at hm
    exact hm.trans hdist
  · intro a
    rw [reduce_polynomial_identity_to_S a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end additive_combinatorics_sieve
