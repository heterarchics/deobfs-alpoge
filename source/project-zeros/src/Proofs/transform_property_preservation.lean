module

public import Proofs.spectral_frame_parameters
public import Proofs.cone_evaluation_bounds_3
public import Proofs.equidistribution_density

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_transform_stability

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

variable {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' ceiling_of_N : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]

theorem transformed_tuple_preserves_property (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
    (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)) (hU : uniform_random_variable (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    uniform_random_variable (fun ω k => combine_zmod_values ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (ceiling_of_N k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((ceiling_of_N k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.indep_equiv_map hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (combine_zmod_values ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, combine_zmod_values]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact pair_uniformity_implies_first_component h1

end spectral_character_approximation.product_transform_stability
