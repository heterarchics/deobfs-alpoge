module

public import Proofs.sl2_filtered_module
public import Proofs.submodule_filtration_basis
import Proofs.peeling_filtration

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

omit [Infinite K] in
theorem exists_complementary_subtower (G : orthogonal_decomposition_probabilistic_independence_bounds M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (c₁ : ∀ i, IsCompl (P i) (G.lower_tail_sup i))
    (c₂ : ∀ i, IsCompl (P i) (G.upper_tail_sup (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K 1 1 n)) ≤ P (j - n)) :
    ∃ S : filtered_module_structure M, S.toorthogonal_decomposition_probabilistic_independence_bounds = G ∧ (∀ i, (G.upper_tail_sup i).sub_map_by_endomorphism (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, displacement_bound_condition (P i) (G.lower_tail_sup i) T) →
        (∀ i, displacement_bound_condition (P i) (G.upper_tail_sup (-i)) T) → S.filter_structure_shift_lift_convexity T := by
  have hl : ∀ i, G.reversed_projection.lower_tail_sup i = G.upper_tail_sup (-i) := peeling_divided_power_structure.index_negation_symmetry G
  obtain ⟨U, u, hu⟩ := peeling_divided_power_structure.exists_inverse_of_two_mod_p_pow G anti c₁ k₁
  obtain ⟨V, v, boolean_component_weight⟩ := peeling_divided_power_structure.exists_inverse_of_two_mod_p_pow G.reversed_projection anti (fun i => hl i ▸ c₂ i) fun n j => by
    rw [peeling_divided_power_structure.reversed_function_action]; convert k₂ n j using 4; simp only [binomial_coefficient_seq]; ring_nf
  refine ⟨⟨G, U, V, u, v, hu.zero, boolean_component_weight.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_,
    fun β i j h => ?_, hu.add, boolean_component_weight.add, fun i => by rw [hu.flag, ← G.reversed_projection_value, boolean_component_weight.flag]⟩, rfl, hu.flag,
    fun T hπ h₁ h₂ => ⟨hπ, fun l => ⟨hu.lift_matrix_invariance T hπ h₁ l, boolean_component_weight.lift_matrix_invariance T (fun _ => hπ _) (hl · ▸ h₂ _) l⟩⟩⟩
  · have := boolean_component_weight.deg (-i - l - 1) l; dsimp only [orthogonal_decomposition_probabilistic_independence_bounds.reversed_projection] at this; ring_nf at this ⊢; exact this
  · have := boolean_component_weight.low β (-i - l - 1) l; dsimp only [orthogonal_decomposition_probabilistic_independence_bounds.reversed_projection] at this; ring_nf at this ⊢; exact this
  · have := boolean_component_weight.up β (-i - 1) (-j - 1) (by omega); dsimp only [orthogonal_decomposition_probabilistic_independence_bounds.reversed_projection] at this; ring_nf at this
    exact this

end entropy_decomposition_determinant.probabilistic_independence_bounds
