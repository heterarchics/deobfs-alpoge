module
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.iterate_step_gap_bounds

def fin_pred (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then om 0 + max γ 0 else om (i - 1)

def scaled_error_bound_gamma (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((fin_pred γ om i + om i) / 2 - e) 0

def error_bound_no_gamma (e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((om i + om (i + 1)) / 2 - e) 0

def scaled_length (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i => (scaled_error_bound_gamma γ e om i + error_bound_no_gamma e om i) / 2

def fold_list (γ e : ℝ) (N : ℕ) : ℕ → ℝ := (scaled_length γ e)^[N] 0

end additive_combinatorics_sieve.iterate_step_gap_bounds
