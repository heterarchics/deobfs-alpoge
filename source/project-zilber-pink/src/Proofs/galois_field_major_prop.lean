module
public import Proofs.field_approximation_condition
public import Proofs.field_sieve_approximation_2
public import Proofs.diophantine_approximation_majorant

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

def galois_field_major_prop (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure l : ℝ) (Y q : ℕ) [NeZero q],
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 2 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → Real.log G ≤ AuxiliaryDataStructure →
    ω.bounded_support_step (l ^ c) (Real.exp AuxiliaryDataStructure) → w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ → 100 * AuxiliaryDataStructure ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G →
    l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y → w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → Real.log q ≤ AuxiliaryDataStructure →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) β (fun _ => q) (l * AuxiliaryDataStructure ^ c) (200 / S)

end additive_combinatorics_sieve.Field.field_galois_approximation
