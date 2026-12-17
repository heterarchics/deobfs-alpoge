module

public import Proofs.graded_ring_sl2_structure
public import Proofs.basis_transform_filtration
import Proofs.peeling_flag_decomposition

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

omit [Infinite K] in
theorem exists_compatible_subgroup (G : orthogonal_decomposition_probabilistic_independence_bounds M) (P : ℤ → M.Sub Unit) (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.lower_tail_sup i))
    (c₂ : ∀ i, IsCompl (P i) (G.upper_tail_sup (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).map_algEndo (G.over_of_apply (binomial_coefficient_sequence K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).map_algEndo (G.over_of_apply (binomial_coefficient_sequence K 1 1 n)) ≤ P (j - n)) :
    ∃ S : graded_ring_structure_probabilistic_independence_bounds M, S.toorthogonal_decomposition_probabilistic_independence_bounds = G ∧ (∀ i, (G.upper_tail_sup i).map_algEndo (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, displacement_control_property (P i) (G.lower_tail_sup i) T) → (∀ i, displacement_control_property (P i) (G.upper_tail_sup (-i)) T) →
        S.filter_structure_shift_lift_convexity T := by
  obtain ⟨U, u, hu⟩ := peeling_divided_power_structure.exists_modular_inverse_of_two G anti c₁ k₁
  obtain ⟨V, v, boolean_component_weight⟩ := peeling_divided_power_structure.exists_modular_inverse_of_two G.reversed_filtration anti (fun i => peeling_divided_power_structure.dual_ideal_neg_index G i ▸ c₂ i) fun n j => by
    have : (fun i => binomial_coefficient_sequence K (-1) 0 n (-i - 1)) = binomial_coefficient_sequence K 1 1 n := funext fun i => by
      simp only [binomial_coefficient_sequence]
      congr 2
      ring
    rw [peeling_divided_power_structure.dual_scalar_action_reflect, this]
    exact k₂ n j
  have top : ∀ i (l : ℕ), G.reversed_filtration.π (-(i + l) - 1 + l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, boolean_component_weight.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, boolean_component_weight.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.stab_u T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, peeling_divided_power_structure.dual_pi_neg_index] using boolean_component_weight.deg (-(i + l) - 1) l
  · simpa only [top, peeling_divided_power_structure.dual_pi_neg_index] using boolean_component_weight.low β (-(i + l) - 1) l
  · simpa only [peeling_divided_power_structure.dual_pi_neg_index] using boolean_component_weight.up β (-i - 1) (-j - 1) (by omega)
  · rw [hu.flag, ← G.reversed_upper_eq_lower, boolean_component_weight.flag]
  · exact boolean_component_weight.stab_u T (fun i => hT _) (fun i => peeling_divided_power_structure.dual_ideal_neg_index G i ▸ h₂ i) l
end entropy_decomposition_determinant.probabilistic_independence_bounds
