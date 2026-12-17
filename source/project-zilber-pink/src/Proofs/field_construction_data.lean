module
public import Proofs.norm_coverage_condition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure field_construction_data_main_existence_theorem_2 (w : main_construction_data_additive_combinatorics_sieve L) (c c₂ cF : ℕ) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, saturation_set → uniform_ball w.D (q α))
    (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) where
  sc₂ : sieve_parameter_context
  inner : scaled_schedule_condition w sc sc₂ g c₂ cF
  lv : extended_tiling_structure w c sc sc₂ g σ iA commuting_subalgebra_def S q J X V Ps
  ctx : ∀ p ∈ Ps, field_data_structure_main_existence_theorem w c₂ cF sc₂ (increase_K_by_log_T g sc.T) sc.T σ p κ
  ia_eq_ia : ∀ p (hp : p ∈ Ps), (ctx p hp).iA = iA
  gamma_power_bound : ∀ p (hp : p ∈ Ps), (ctx p hp).Γ = power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T)
  bounded_family_cond : ∀ p (hp : p ∈ Ps), (ctx p hp).bounded_family_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
