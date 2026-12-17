import Proofs.tower_equidistribution_conjectures
import Proofs.weight_height_monotonicity

namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (filtration_submodule_graded_ideal_witt_constructions comap_submodule_graded_ideal_witt_constructions int_to_witt_vector indicator_function_graded_ideal_witt_constructions weight_lt_submodule_graded_ideal_witt_constructions_2)

theorem congruent_kernel_inclusion_trivial : congruent_kernel_inclusion := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h : hilbert_nullstellensatz_core.submodule_from_lattice p dep ((1 - e) * N) y K ≤
      (map_to_submodule p dep N ((1 - e) * N)
        (((K.map (affine_interpolation_map e)).map (G.map_3 y')).map (shift_by_real e))).comap
        (filtration_submodule_graded_ideal_witt_constructions p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := multivariate_polynomial_homogeneous.tower_double_exp_bound.height_monotonicity_under_congruence p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) (y' z)) (indicator_function_graded_ideal_witt_constructions T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e) * N)
      rw [show ((1 - e) * γ + e - e) * N = γ * ((1 - e) * N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end bounded_height_framework.power_of_two_bounds_2
