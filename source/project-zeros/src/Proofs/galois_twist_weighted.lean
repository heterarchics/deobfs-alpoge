module
public import Proofs.compose_projection_inclusion
public import Proofs.exp_weighted_pair_construction
public import Proofs.weighted_entropy_defs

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

def eval_composed_map (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {κ ν : Type} [Fintype κ] {reindexed_Q : ν → ℕ} (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X :=
  (w.pair_equiv_fin_mul p).base_point (matrix_patch w.W (fun α => compose_projection_inclusion p (X (pos α))) s)

def res_weighted_sum (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {κ ν : Type} [Fintype κ] {reindexed_Q : ν → ℕ} (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  matrix_patch (w.A.res p.1.P) (fun α => compose_projection_inclusion p (X (pos α))) t

open Classical in
def extend_family_by_positions (w : main_construction_data_additive_combinatorics_sieve L) {κ ν : Type} {reindexed_Q : ν → ℕ} (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → product_finite_type → vec_mod_q w.D ω) : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ) :=
  fun γ => if h : ∃ α, pos α = γ then w.elementary_row_map 1 (X γ) (w.twisted_module_map 1 (W h.choose)) else X γ

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
