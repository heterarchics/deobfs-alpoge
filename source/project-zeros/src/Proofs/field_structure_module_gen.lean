module
public import Proofs.galois_twist_weighted
public import Proofs.norm_coverage_conditions
public import Proofs.galois_approximation_properties
public import Proofs.independent_rename_partition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure field_structure_predicates {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {delta_mul_preserves_relation : ℝ}
    (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation) (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → product_finite_type → vec_mod_q w.D ω) : Prop where
  delta_mul_bound : delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹
  bounded_family_cond : K.bounded_family_condition reindexed_Q a
  card : (Fintype.card ν : ℝ) ≤ r_val ^ 4
  h_proper_analytic_15 : uniform_random_variable (fun o γ => X γ o)
  squared_norm_general_construction : norm_from_origin (Λ.def_height_bounds_and_constructions_3 X) ^ 2 ≤ r_val ^ 6
  inj : Function.Injective pos
  proper_analytic_action_22 : uniform_random_variable (fun o => ((fun γ => X γ o), (fun α => W α o)))
  dvd : prime_ideal_degree p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * reindexed_Q (pos α) / 4

def module_generated_by_family (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {κ : Type} {ω : ℕ} (W : κ → product_finite_type → vec_mod_q w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → vec_mod_q w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = span_of_finset_pairwise Finset.univ fun i => s i • kernel_quotient_path_construction (w.A.res p.1.P) (fun o => f i fun α => W α o)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
