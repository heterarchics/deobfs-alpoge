import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

private theorem digit_projections_independent {j : ℕ} {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    proper_analytic_action_data (distribution_concentration_property p 0 ∘ L) ∧ proper_analytic_action_data (divide_to_zmod_p_pow_j p j ∘ L) ∧ Indep (distribution_concentration_property p 0 ∘ L) (divide_to_zmod_p_pow_j p j ∘ L) :=
  indep_pair_iff_probabilistic_independence_bounds_3.1 (convex_finset_sum_and_digit_independence.bijective_map_preserves_independent hL (digit_trunc_bijective j))

private theorem measure_decomposition_additive {j : ℕ} {L : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L) :
    gamma_condition W L = gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ gamma_condition W (divide_to_zmod_p_pow_j p j ∘ L) := by
  rw [← (indep_pair_map_add_and_orthogonal (digit_projections_independent hL).2.2).1]
  exact W_eq_of_mutual_equiv (fun _ _ e => (digit_trunc_bijective j).1 e) fun _ _ e => by simp only [pair_height_add, Function.comp, e]

private theorem level_j_measure_equals_global {D : dense_data_structure W} {η l : ℝ} (L : iterative_sequence_structure D η l) :
    ∀ j (E : saturation_set → ZMod (p ^ j)), proper_analytic_action_data E → approximation_bound_with_error L j j E = gamma_condition W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show approximation_bound_with_error L 0 0 = L.G 0 from rfl, L.zero]
    exact ((W_eq_of_mutual_equiv (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (W_const_eq_zero ())).symm
  | j + 1, E, hE => by
    rw [measure_decomposition_additive hE, ← level_j_measure_equals_global L j _ (digit_projections_independent hE).2.1]
    rfl

theorem ladder_top_level_identity_holds : ladder_top_level_identity := by
  intro p _ _ W _ j l η D L E hE
  exact level_j_measure_equals_global L j E hE

end bounded_height_framework.E.lattice_approximation_construction
