module
public import Proofs.field_approximation_condition
public import Proofs.field_sieve_galois_approximation
public import Proofs.capped_ratio_index

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

def galois_field_diophantine_approximation_property (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (ω : prime_weight_structure) (S G : ℝ), w.ultrafilter_growth_data ω S G →
    ∀ (Y n N' : ℕ) [NeZero (Y * N')], w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 → S ^ c ≤ (Y : ℝ) →
      ∃ V : Fin 2 → saturation_set → 𝓞 L, w.field_condition_prop ω S n V β (Y * N') ∧
        ∀ (t : ℝ) (k B i₀ : ℕ), S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → 2 ≤ B →
          (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
          w.active_positive_weighted_pair ω S n V (adjusted_difference t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8) (Y ^ 2) t
            ((k : ℝ) * t)
            (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2))

end additive_combinatorics_sieve.Field.field_galois_approximation
