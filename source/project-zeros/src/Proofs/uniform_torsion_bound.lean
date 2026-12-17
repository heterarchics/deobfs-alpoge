module
public import Proofs.binomial_cone_transform
public import Proofs.periodic_norm_bounds
public import Proofs.torsion_torque_bound
public import Proofs.truncation_convergence_bound
public import Proofs.p_adic_approximation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair M}

theorem exists_uniform_torsion_bound (zeta_vanishes_on_singleton : ∀ a, N.up.pushforward_measure {a} = 0) {y : M.F} {A : ℝ}
    (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ}
    (hfp : ∀ D, D₀ ≤ D → N.bounded_lattice_approximation p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ), (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D ≠ 1 →
      entropy_decomposition_determinant.module_map_teichmuller.corner_distance_structure (twist_map_composition N (C⁻¹ • y) ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (units_to_order_iso_sub (N.tor p D t)⁻¹ • C⁻¹ • y)
        (3 / (p : ℝ) ^ D) := by
  obtain ⟨C, hC, hs⟩ := truncation_convergence.truncation_convergence_bound htop hbot hfp
  exact ⟨C, hC, fun D t ht => p_adic_approximation.p_adic_approximation_bound zeta_vanishes_on_singleton hs D t ht⟩

end spectral_character_approximation.cone_evaluation_bounds
