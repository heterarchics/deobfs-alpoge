import Proofs.covering_structure_spectral
import Proofs.smooth_finsum_symmetry

set_option autoImplicit false

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem trivial_chain_implies_operator_pullback : extended_hypotheses_spectral_sl2_analytic_3 → dual_map_properties → operator_class_pullback := by
  intro _ hL n a Z Γ Y π Ω hc μ hT
  obtain ⟨w', f', hT⟩ := hT
  obtain ⟨-, -, -, hU, -, hS⟩ := hL n a Z Γ Y π Ω hc
  refine ⟨fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y, fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y, fun c x c_prime_is_valid hx => ?_⟩
  obtain ⟨c', up, ev⟩ := hS c x hx
  have t0 : ∀ i, c x ∈ (c' i).target := ev.self_of_nhds.1
  have U := fun i => (hU (c' i) c (up i)).2.1
  have H : ∀ i, (∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ (pullback_vector_field w' (c' i)) z ∧
      P_monotone_decreasing (pullback_endomorphism (μ ∘ π) (c' i) z) = P_monotone_decreasing (fderiv ℝ (pullback_vector_field w' (c' i)) z)) ∧ ContDiffAt ℝ ∞ (f' ∘ (c' i).symm) (c x) ∧
      ∀ k, power_basis_from_adjoin k (f' ∘ (c' i).symm) (c x) = ∑ j, pullback_vector_field w' (c' i) (c x) j * pull_map Y.g (c' i) (c x) j k := by
    intro i
    obtain ⟨⟨-, -, h1⟩, h2⟩ := hT (c' i) ((c' i).symm (c x)) ((hU (c' i) c (up i)).1 c_prime_is_valid) ((c' i).map_target (t0 i))
    rw [(c' i).right_inv (t0 i)] at h1 h2
    exact ⟨h1, h2⟩
  have eval_at_point_derivation_wronskian_galois_invariance : pullback_vector_field (fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y) c =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, pullback_vector_field w' (c' i) z := by
    filter_upwards [ev] with z hz
    have e : ∀ i, pullback_vector_field w' (c' i) z = continuous_linear_map c z (w' ((c' i).symm z)) := fun i => by
      rw [← (U i z (hz.1 i)).2.2.2]
      rfl
    change continuous_linear_map c z ((a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, w' y) = _
    rw [ideal_theory_prime.ef hz.2 w', map_smul, map_sum, Finset.sum_congr rfl fun i _ => e i]
  have lift_upper_half_plane : ((fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y) ∘ c.symm) =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, (f' ∘ (c' i).symm) z := by
    filter_upwards [ev] with z hz
    change (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, f' y = _
    rw [ideal_theory_prime.ef hz.2 f']
    rfl
  have mF := ideal_theory_prime.step_mean _ lift_upper_half_plane fun i => (H i).2.1
  refine ⟨⟨c_prime_is_valid, hx, ?_⟩, mF.1, fun k => ?_⟩
  · filter_upwards [ev, eval_at_point_derivation_wronskian_galois_invariance.eventuallyEq_nhds, eventually_all.2 fun i => (H i).1] with z hz h1 h2
    have m := ideal_theory_prime.step_mean _ h1 fun i => (h2 i).1
    refine ⟨m.1, ?_⟩
    rw [m.2]
    refine ideal_theory_prime.avg_symmetric_operator_equality hc.matrix_determinant_polynomial_ideal_saturation_main_theorems.1 (complex_structure_I n) _ _ fun i => ?_
    obtain ⟨-, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := U i z (hz.1 i)
    have e : pullback_endomorphism (μ ∘ π) (c' i) z = pullback_endomorphism μ c z := by
      simp only [pullback_endomorphism, Function.comp_apply, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2]
    have h3 := (h2 i).2
    rw [e] at h3
    exact h3
  · rw [power_basis_from_adjoin, mF.2, eval_at_point_derivation_wronskian_galois_invariance.self_of_nhds]
    refine ideal_theory_prime.complex_linear_combination_sum _ _ _ _ _ (fun j => pull_map Z.g c (c x) j k) fun i => ?_
    obtain ⟨-, u1, primrec_snd_unpair, -⟩ := U i _ (t0 i)
    have e : pull_map Y.g (c' i) (c x) = pull_map Z.g c (c x) := by
      rw [pull_map, pull_map, hc.g, u1, primrec_snd_unpair]
    have h3 := (H i).2.2 k
    rw [e] at h3
    exact h3

end ideal_saturation_main_theorems.spectral_sl2_analytic
