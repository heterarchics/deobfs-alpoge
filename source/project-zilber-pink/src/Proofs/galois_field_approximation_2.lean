module
public import Proofs.field_approximation_condition
public import Proofs.field_sieve_approximation_2
public import Proofs.decay_rate_existence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

def main_prop_existence (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ → 2 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → Real.log G ≤ AuxiliaryDataStructure →
    Real.log Y ≤ AuxiliaryDataStructure → 2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k →
    ((k : ℝ) * S) ^ c ≤ lam / k → lam ^ c ≤ Y → lam ^ 3 ≤ G → w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S →
    w.compatibility_condition_extension_data_boundedness ω S n (fun (_ : Nat.Primes) (_ : Unit) => additive_combinatorics_sieve.fold_list (additive_combinatorics_sieve.decay_rate_function k lam) (1 / (2 * B)) N) β
      (fun _ => q) (N * lam * z * AuxiliaryDataStructure ^ c) (10 * N / S)

end additive_combinatorics_sieve.Field.field_galois_approximation
