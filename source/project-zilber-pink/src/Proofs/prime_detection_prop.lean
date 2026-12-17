module
public import Proofs.modular_assignment_setup

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def prime_detection_prop : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    ultrafilter_growth_data ω S G → 100 ≤ T → T ^ c ≤ S → ω.frame_prop_condition Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T → 1 ≤ j → j ≤ n →
    1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.compatibility_condition_extension_data_boundedness ω S n (fun (_ : Nat.Primes) (_ : Unit) => extract_fin_option j (Set.Ioc lo hi)) (fun _ => q) (hi * T ^ c) T⁻¹

end additive_combinatorics_sieve
