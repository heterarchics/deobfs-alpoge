module
public import Proofs.crt_independence_lift

@[expose] public section

noncomputable section
open MeasureTheory
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem extension_of_property {Γ Θ : Type} [Fintype Γ] [Fintype Θ] [Nonempty Θ] (Z : product_finite_type → Γ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    ∃ W : product_finite_type → Θ, uniform_random_variable (fun ω => (Z ω, W ω)) := by
  obtain ⟨W, hW, hI⟩ := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.exists_independent_witness (σ := Unit) (Γ := fun _ => Γ) (fun _ => Z)
    (fun _ => one_point_weighted_sum_probabilistic_independence_bounds.1) Θ
  refine ⟨W, indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨one_point_weighted_sum_probabilistic_independence_bounds, hW, one_point_weighted_sum_probabilistic_independence_bounds.1, hW.1, fun c z => ?_⟩⟩
  have h := hI.2.2 (fun _ => c) z
  simp only [funext_iff, forall_const] at h
  exact h

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2

end
