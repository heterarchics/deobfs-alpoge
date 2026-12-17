import Mathlib
import Proofs.constructible_zero_bounds
import Proofs.weighted_zero_count

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

noncomputable section

def real_part (t : ℝ) : ℝ := 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2))
def imag_part (u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 4)) / 2
def complex_test_function (t u : ℝ) : ℂ := real_part t + (3 / 4 + imag_part u) * Complex.I
def eval_at_fin_sum_equiv {ι ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : ℂ := complex_test_function (x (e₁ n)) (x (e₂ n))

def j_extended_combined_conditions : Prop :=
  (∃ K : zero_count_main.local_data_structure_local_embedding_approximation_2 8, ∀ (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] (e₁ e₂ : ν → ι) (S : ℕ),
    Function.Injective (Sum.elim e₁ e₂) → 16 ≤ S → Fintype.card ι ≤ S →
      ∃ L : List (zero_count_main.expressible_with_equality_constraint ι), K.ok S L ∧ ∀ n,
        (fun x => (eval_at_fin_sum_equiv e₁ e₂ x n).re) ∈ zero_count_main.W L ∧ (fun x => (eval_at_fin_sum_equiv e₁ e₂ x n).im) ∈ zero_count_main.W L ∧
        (fun x => (abc_analytic_foundation.upper_half_part (eval_at_fin_sum_equiv e₁ e₂ x n)).re) ∈ zero_count_main.W L ^ 4 ∧
        (fun x => (abc_analytic_foundation.upper_half_part (eval_at_fin_sum_equiv e₁ e₂ x n)).im) ∈ zero_count_main.W L ^ 4) ∧
  Continuous (fun p : ℝ × ℝ => complex_test_function p.1 p.2) ∧ Function.Injective (fun p : ℝ × ℝ => complex_test_function p.1 p.2) ∧
  Set.range (fun p : ℝ × ℝ => complex_test_function p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im}

end

end bounded_height_finiteness.K
