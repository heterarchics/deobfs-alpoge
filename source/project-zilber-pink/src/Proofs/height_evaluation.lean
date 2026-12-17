module
public import Proofs.field_construction_data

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

def height_evaluation_function (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.valuation_lifting sc (q α) (a α)) (X : ∀ α, saturation_set → uniform_ball w.D (q α))
    {Θ : κ → Type} (V : ∀ α, saturation_set → Θ α) (pure_shimura_bounds_composite_structure : w.W.M.F) (s : κ → transcendental_witness L → ℝ) (p : transcendental_witness L) : ℝ :=
  (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((w.product_over_indexed_galois_families J X ⊞₂ pure_shimura_bounds_composite_structure) ⊞₂ gamma_condition w.W (fun o α => V α o))
    ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (convex_combination_probabilistic_independence_bounds_3 w.W (fun α o => (p.1.ι (w.twisted_module_map 1 (X α) o), V α o)) (fun α => (s α p).toNNReal)))

def bounding_sum_expression (sc : sieve_parameter_context) (g : Parameters) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → transcendental_witness L → ℝ) (p : transcendental_witness L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def weighted_morphism_construction (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, saturation_set → uniform_ball w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  convex_combination_probabilistic_independence_bounds_3 w.W (fun α o => p.1.ι (w.twisted_module_map 1 (Y α) o)) t

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
