module
public import Proofs.mollifier_step_functions
public import Proofs.modular_approximation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve)

def digits_to_matrix_element (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : product_finite_type → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).core_morphism_map ((w.digits P).filter_set_def γ e)

def approximation_closeness_property (ω : prime_weight_structure) (f : ℝ → ℝ≥0) {q : ℕ} (X : product_finite_type → ZMod q) (y : w.A.M.F) (δ τ ε : ℝ) : Prop :=
  ω.weight_exception_sum_bound ε fun P => ∀ e : product_finite_type → ZMod (P : ℕ), exceptional_set_density_prop τ e (lift_vec_to_O X) → dist (w.A.field_map P y) (w.digits_to_matrix_element P f e) ≤ δ

def entropy_swap_bounds (ω : prime_weight_structure) (f : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (R B δ τ ε : ℝ) : Prop :=
  ∀ X : product_finite_type → ZMod q, uniform_random_variable X → ∃ y, IsRat w.d y R B ∧ w.approximation_closeness_property ω f X y δ τ ε

end main_construction_data_additive_combinatorics_sieve

def function_bounded_below_by_mu_over_k (k : ℕ) (f : ℝ → ℝ≥0) : Prop := ∀ μ : ℝ, f μ = 0 ∨ (2 * μ / k ≤ (f μ : ℝ) ∧ (f μ : ℝ) ≤ μ)

def lower_bound_function (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => if f μ = 0 then 0 else Real.toNNReal μ / k


def upper_bound_function_additive_combinatorics_sieve (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

def galois_field_major_prop : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G L l : ℝ) (Y q : ℕ) [NeZero q],
    ultrafilter_growth_data ω S G → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → ω.bounded_support_step (l ^ c) (Real.exp L) →
    ω.frame_prop_condition Y (S ^ c)⁻¹ → 100 * L ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G → l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y →
    parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → Real.log q ≤ L →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) (fun _ => q) (l * L ^ c) (200 / S)

end additive_combinatorics_sieve
