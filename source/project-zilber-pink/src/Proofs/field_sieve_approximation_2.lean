module
public import Proofs.field_sieve_construction
public import Proofs.modular_assignment_setup

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

def ultrafilter_growth_data (ω : prime_weight_structure) (S G : ℝ) : Prop := additive_combinatorics_sieve.ultrafilter_growth_data ω S G ∧ w.monotone_predicate_le ω ∧ w.supported_by_K_only ^ 10 ≤ S

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def parameter_size_constraints_complexity_degree_bounds (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

def valid_modular_assignment (P : Nat.Primes) (n : ℕ) (τ : ℝ) (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) (V : σ → saturation_set → 𝓞 L) : Prop :=
  proper_analytic_action_data (fun o α => E α o) ∧ ∀ α, probability_x (fun o => E α o ≠ w.gamma_existence_2 P n (V α o)) ≤ τ

def chain_and_tails_property (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → saturation_set → 𝓞 L) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, decreasing_truncated_sequence_prop n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), w.valid_modular_assignment P n (delta_i S) E V

def approximation_bound_condition_field_sieve_construction (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → saturation_set → 𝓞 L)
    (R B e : ℝ) : Prop :=
  ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), w.valid_modular_assignment P n (delta_i S) E V →
        dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) E) ≤ f P

def approximation_with_fixed_radius (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → saturation_set → 𝓞 L) (B e : ℝ) :
    Prop :=
  w.approximation_bound_condition_field_sieve_construction ω S n a V (S ^ 3) B e

def compatibility_condition_extension_data_boundedness (ω : prime_weight_structure) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : σ → ℕ)
    [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : (α : σ) → saturation_set → uniform_ball w.D (q α), proper_analytic_action_data (fun o α => X α o) →
    w.approximation_with_fixed_radius ω S n a (fun α o => inv_apply_2 (w.ext_galois_basis β) (X α o)) B e

end Family

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
