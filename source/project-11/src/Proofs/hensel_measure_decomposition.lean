import Proofs.lattice_approximation_construction_2
import Proofs.independent_pair_maps

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

private theorem digit_projections_independent {j : ℕ} {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    uniform_random_variable (zmod_digit_extraction p 0 ∘ L) ∧ uniform_random_variable (zmod_divide_by_p p j ∘ L) ∧ Indep (zmod_digit_extraction p 0 ∘ L) (zmod_divide_by_p p j ∘ L) :=
  indep_pair_iff_probabilistic_independence_bounds_2.1 (convex_finset_sum_and_digit_independence.bijective_image_preserves_property hL (digit_carry_pair_bijective j))

private theorem measure_decomposition_additive {j : ℕ} {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    kernel_quotient_path_construction W L = kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L) ⊞₂ kernel_quotient_path_construction W (zmod_divide_by_p p j ∘ L) := by
  rw [← (independent_gaussian_additivity (digit_projections_independent hL).2.2).1]
  exact invariant_under_mutual_refinement (fun _ _ e => (digit_carry_pair_bijective j).1 e) fun _ _ e => by simp only [shifted_pair, Function.comp, e]

private theorem level_j_measure_equals_global {D : dense_data_structure W} {η l : ℝ} (L : step_finite_decomposition D η l) :
    ∀ j (E : product_finite_type → ZMod (p ^ j)), uniform_random_variable E → digit_value L j j E = kernel_quotient_path_construction W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show digit_value L 0 0 = L.G 0 from rfl, L.zero]
    exact ((invariant_under_mutual_refinement (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (gaussian_measure_constant_zero ())).symm
  | j + 1, E, hE => by
    rw [measure_decomposition_additive hE, ← level_j_measure_equals_global L j _ (digit_projections_independent hE).2.1]
    rfl

theorem ladder_top_level_identity_holds : ladder_top_level_identity := by
  intro p _ _ W _ j l η D L E hE
  exact level_j_measure_equals_global L j E hE

end bounded_height_framework.E.lattice_approximation_construction
