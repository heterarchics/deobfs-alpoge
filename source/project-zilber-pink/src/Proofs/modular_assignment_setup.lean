module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def sqrt_three_tau_power_plus_tau_h (τ h : ℝ) : ℝ := Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h)

def delta_i (S : ℝ) : ℝ := S⁻¹ ^ 20

def ultrafilter_growth_data (ω : prime_weight_structure) (S G : ℝ) : Prop :=
  100 ≤ S ∧ S ^ 50 ≤ G ∧ Real.log G ≤ S ∧ G ^ 1000 ≤ ω.Λ

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def valid_modular_assignment {m : ℕ} [NeZero m] (τ : ℝ) (E : σ → saturation_set → ZMod m) (V : σ → saturation_set → ℤ) : Prop :=
  proper_analytic_action_data (fun o α => E α o) ∧ ∀ α, probability_x (fun o => E α o ≠ real_span_lie m (V α) o) ≤ τ

def chain_and_tails_property (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → saturation_set → ℤ) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, decreasing_truncated_sequence_prop n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment (delta_i S) E V

def parameter_size_constraints_complexity_degree_bounds (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve)

def cone_module_from_family (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) :
    (w.A.res P).M.F :=
  span_of_finset_pairwise Finset.univ fun α => w.span_membership_set P n (a α) (E α)

def approximation_bound_condition_field_sieve_construction (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → saturation_set → ℤ) (R B e : ℝ) : Prop :=
  ∃ (y : w.A.M.F) (f : Nat.Primes → ℝ), IsRat w.d y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment (delta_i S) E V →
        dist (w.A.field_map P y) (w.cone_module_from_family P n (a P) E) ≤ f P

def approximation_with_fixed_radius (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → saturation_set → ℤ) (B e : ℝ) : Prop :=
  w.approximation_bound_condition_field_sieve_construction ω S n a V (S ^ 3) B e

def compatibility_condition_extension_data_boundedness (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) :
    Prop :=
  ∀ X : (α : σ) → saturation_set → ZMod (q α), proper_analytic_action_data (fun o α => X α o) → w.approximation_with_fixed_radius ω S n a (fun α => inv_apply_2 (X α)) B e

end main_construction_data_additive_combinatorics_sieve
end Family

end additive_combinatorics_sieve
