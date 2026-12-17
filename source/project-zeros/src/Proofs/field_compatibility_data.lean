module
public import Proofs.norm_coverage_conditions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure field_construction_data_main_existence_theorem_2 (w : main_construction_data_additive_combinatorics_sieve L) (c c₂ cF : ℕ) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, product_finite_type → vec_mod_q w.D (q α))
    (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) where
  sc₂ : sieve_parameter_context
  inner : scaled_schedule_condition w sc sc₂ g c₂ cF
  lv : extended_tiling_structure w c sc sc₂ g σ iA exponential_map_definition S q J X V Ps
  ctx : ∀ p ∈ Ps, field_data_structure_main_existence_theorem w c₂ cF sc₂ (filter_params g sc.T) sc.T σ p κ
  ia_eq_ia : ∀ p (hp : p ∈ Ps), (ctx p hp).iA = iA
  gamma_power_bound : ∀ p (hp : p ∈ Ps), (ctx p hp).Γ = power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T)
  bounded_family_cond : ∀ p (hp : p ∈ Ps), (ctx p hp).bounded_family_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA exponential_map_definition S)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
