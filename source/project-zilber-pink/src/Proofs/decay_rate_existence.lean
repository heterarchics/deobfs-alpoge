module
public import Proofs.modular_assignment_setup
public import Proofs.matrix_sieve_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def decay_rate_function (k : ℕ) (lam : ℝ) (μ : ℝ) : ℝ := 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam

def main_prop_existence : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G L z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    ultrafilter_growth_data ω S G → ω.frame_prop_condition Y (S ^ c)⁻¹ → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → Real.log Y ≤ L →
    2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → ((k : ℝ) * S) ^ c ≤ lam / k →
    lam ^ c ≤ Y → lam ^ 3 ≤ G → parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q) → 1 ≤ z → Real.log q ≤ z → z ≤ Real.sqrt S →
    w.compatibility_condition_extension_data_boundedness ω S n (fun (_ : Nat.Primes) (_ : Unit) => fold_list (decay_rate_function k lam) (1 / (2 * B)) N) (fun _ => q)
      (N * lam * z * L ^ c) (10 * N / S)

end additive_combinatorics_sieve
