module
public import Proofs.sieve_truncated_sequence
public import Proofs.weighted_prime_exception
public import Proofs.norm_approximation_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

theorem rational_approximation_sum_existence (hA : d.good_curve_structure 2000) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      ω.weight_exception_sum_bound δ fun P => dist (A.field_map P w) (A.field_map P y ⊞₂ A.field_map P z) ≤ δ ∧
        dist y z ≤ dist (A.field_map P y) (A.field_map P z) + δ := by
  obtain ⟨w, h1, h2, -, h3⟩ := rational_addition_approximation hA ω hS hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨w, h1, h2, h3⟩

end additive_combinatorics_sieve
