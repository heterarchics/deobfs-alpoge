module
public import Proofs.galois_twist_approximation
public import Proofs.norm_coverage_condition
public import Proofs.galois_approximation_props
public import Proofs.independent_rename_partition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure field_structure_predicates {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {delta_mul_preserves_relation : ℝ}
    (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → saturation_set → uniform_ball w.D ω) : Prop where
  delta_mul_bound : delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹
  bounded_family_cond : K.bounded_family_condition algebraic_closure_Q_in_C a
  card : (Fintype.card ν : ℝ) ≤ r_val ^ 4
  h_proper_analytic_7 : proper_analytic_action_data (fun o γ => X γ o)
  squared_norm_general_construction : p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ r_val ^ 6
  inj : Function.Injective pos
  proper_analytic_action_13 : proper_analytic_action_data (fun o => ((fun γ => X γ o), (fun α => W α o)))
  dvd : prime_ideal_degree p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * algebraic_closure_Q_in_C (pos α) / 4

def module_generated_by_family (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {κ : Type} {ω : ℕ} (W : κ → saturation_set → uniform_ball w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → uniform_ball w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = span_of_finset_pairwise Finset.univ fun i => s i • gamma_condition (w.A.res p.1.P) (fun o => f i fun α => W α o)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
