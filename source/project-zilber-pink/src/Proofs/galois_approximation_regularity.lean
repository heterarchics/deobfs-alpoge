module
public import Proofs.field_sieve_galois_approximation
import Proofs.galois_sieve_regularity
import Proofs.regularity_sieve_property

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

theorem regularity_implies_field_galois_approximation_2 (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {V : Fin 2 → saturation_set → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.field_condition_prop ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.averaging_step ω S G n V := by
  exact galois_sieve_regularity.existence_of_good_bound_galois_sieve_regularity w hreg hR hn

theorem regularity_implies_field_galois_approximation_3 (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {V : Fin 2 → saturation_set → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.field_condition_prop ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.galois_twist_property ω S G n V β q := by
  exact galois_sieve_regularity.main_estimate_under_log_bound w hreg hR hn

end additive_combinatorics_sieve.Field.field_galois_approximation
