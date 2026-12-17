module
public import Proofs.field_compatibility_data

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def height_evaluation_function (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.valuation_lifting sc (q α) (a α)) (X : ∀ α, product_finite_type → vec_mod_q w.D (q α))
    {Θ : κ → Type} (V : ∀ α, product_finite_type → Θ α) (type_e : w.W.M.F) (s : κ → place_type_measure_minkowski_constructions L → ℝ) (p : place_type_measure_minkowski_constructions L) : ℝ :=
  (w.pair_equiv_fin_mul p).b ((w.product_over_indexed_galois_families J X ⊞₂ type_e) ⊞₂ kernel_quotient_path_construction w.W (fun o α => V α o))
    ((w.pair_equiv_fin_mul p).base_point (matrix_patch w.W (fun α o => (p.1.ι (w.twisted_module_map 1 (X α) o), V α o)) (fun α => (s α p).toNNReal)))

def bounding_sum_expression (sc : sieve_parameter_context) (g : Parameters) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → place_type_measure_minkowski_constructions L → ℝ) (p : place_type_measure_minkowski_constructions L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def weighted_morphism_construction (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, product_finite_type → vec_mod_q w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  matrix_patch w.W (fun α o => p.1.ι (w.twisted_module_map 1 (Y α) o)) t

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
