module

public import Proofs.gaussian_measure_bounds
public import Proofs.ultraproduct_quotient_invariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

section irreducible_factor_existence
variable {d : finite_strict_complete_distance.submodule_morphism M N} {V : M.F} {V' : N.F} (h : finite_strict_complete_distance.isometric_submodule_morphism d V V')
include h

theorem quotient_norm_eq_measure (x : M.F) : (d.to_module_map x ⊞₂ V').C_measure_equals = difference_measure x V := by
  have pair : step_function_structure_entropy_decomposition_determinant.joint_step_measure (d.to_module_map x) (d.to_module_map V) = step_function_structure_entropy_decomposition_determinant.joint_step_measure x V := step_function_structure_entropy_decomposition_determinant.eq_when_dist_reversed _ _ _ (h.up_n_eq_low_iff x).le
  have back : d.to_module_map V ⊞₂ (d.to_module_map x ⊞₂ V') = d.to_module_map x := by
    rw [add2_comm]; exact h.H_dominates_image.symm.add_right_inv (h.step_bound_transfer x).symm
  have sum := step_function_structure_entropy_decomposition_determinant.indep_pairing_additive (d.to_module_map V) (d.to_module_map x ⊞₂ V')
  rw [back] at sum
  rw [difference_measure, ← pair, step_function_structure_entropy_decomposition_determinant.pair_measure_swap, sum, ← step_function_structure_entropy_decomposition_determinant.coupling_snd_map_eq (d.to_module_map V), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp

theorem quotient_distance_formula (x y : M.F) : dist (d.to_module_map x ⊞₂ V') (d.to_module_map y ⊞₂ V') = transport_cost_probabilistic_independence_bounds V x y := by
  rw [h.H_dominates_image.symm.shift_isometry (h.step_bound_transfer x).symm (h.step_bound_transfer y).symm, parallel_busemann_eq h]

theorem low_additive_on_V (u : M.F) : d.to_module_map (u ⊞₂ V) ⊞₂ V' = d.to_module_map u := by
  rw [d.smul_preserves_sup (h.up_n_eq_low_iff u), h.H_dominates_image.add_right_inv (h.step_bound_transfer u)]

theorem quotient_truncation_bound (x : M.F) (A : ℝ) :
    dist (d.to_module_map x ⊞₂ V') ((d.to_module_map x ⊞₂ V').is_unit_dilation A.toNNReal) ^ 2 ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂difference_measure x V := by
  rw [step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, quotient_norm_eq_measure h]
  refine integral_mono (integrable_shifted_step_minus_indicator (identity_is_Lp2_gaussian x V) _) (integrable_shifted_step_minus_indicator (identity_is_Lp2_gaussian x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end irreducible_factor_existence

theorem ultraproduct_subgroup_coherence {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{0} K} (U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, finite_strict_complete_distance.group_action_on_matroid (H i) (P i)) : ∃ (B : finite_strict_complete_distance.group_action_on_matroid Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.mk_word S) = U.mk_word fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.exists_action_lift b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.lifted_map_surjective S
    rw [hB, hB]
    exact U.mk_word_eq_of_eq (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.log_cubed_bound (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

end entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
