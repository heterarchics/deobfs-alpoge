module
public import Proofs.galois_field_data_construction
public import Proofs.weighted_prime_exception
public import Proofs.rational_approximation_5

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rational_approximation_sum_existence (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.supported_by_K_only ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S)
    (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.supported_by_K_only * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ω.weight_exception_sum_bound δ fun P => dist (w.truncated_composition_in_kernel P v) (w.truncated_composition_in_kernel P y ⊞₂ w.truncated_composition_in_kernel P z) ≤ δ ∧
        dist y z ≤ dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P z) + δ := by
  obtain ⟨v, h1, h2, -, h3⟩ := rational_addition_approximation w ω hω hS hc hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨v, h1, h2, h3⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
