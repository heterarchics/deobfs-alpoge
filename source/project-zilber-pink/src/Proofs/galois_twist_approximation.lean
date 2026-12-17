module
public import Proofs.compose_projection_inclusion
public import Proofs.exponential_weight_compatibility
public import Proofs.weighted_entropy_sections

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

def is_trivial_section {g : Parameters} {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (x y : ν) (τ : L ≃ₐ[ℚ] L)
    (lo hi : ℝ) : Prop :=
  ∃ A B : (L ≃ₐ[ℚ] L) → CoefficientData g, (∀ τ', a (x, τ') = (A τ').iterative_join) ∧ (∀ τ', a (y, τ') = (B τ').iterative_join) ∧
    (∀ τ', τ' ≠ τ → B τ' = A τ') ∧ (∀ i, (A τ).φ i = 1) ∧ compatible_pair_with_bounds (A τ) (B τ) lo hi

def eval_composed_map (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {κ ν : Type} [Fintype κ] {algebraic_closure_Q_in_C : ν → ℕ} (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X :=
  (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.W (fun α => compose_projection_inclusion p (X (pos α))) s)

def res_weighted_sum (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {κ ν : Type} [Fintype κ] {algebraic_closure_Q_in_C : ν → ℕ} (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (X (pos α))) t

open Classical in
def extend_family_by_positions (w : main_construction_data_additive_combinatorics_sieve L) {κ ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → saturation_set → uniform_ball w.D ω) : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ) :=
  fun γ => if h : ∃ α, pos α = γ then w.elementary_row_map 1 (X γ) (w.twisted_module_map 1 (W h.choose)) else X γ

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
