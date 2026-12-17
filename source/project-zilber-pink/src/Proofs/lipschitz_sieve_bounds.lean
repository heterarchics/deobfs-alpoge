module

public import Proofs.additive_sieve_approximation
public import Proofs.modular_assignment_setup
public import Proofs.p_adic_cone_construction
public import Proofs.weighted_integral_cone

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

def main_separation_property : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), parameter_constraints_main_result_estimates c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, decreasing_truncated_sequence_prop sc.n (a α)) → (∀ α, g.consistent_weighting (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (matrix_entrywise_analytic_analytic_matrix_implicit_function lo hi : ℝ), g.β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function → matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ g.β * sc.T ^ 2 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 →
      hi / lo ≤ q₀ * (1 - 1 / sc.T) →
      (∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ) →
      (∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
        g.β / sc.T ^ 2 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
        matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ) →
    ∀ (N : ℕ) [NeZero N] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (X : saturation_set → ZMod N) (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp),
      (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp sc.T → (Fintype.card hp_decomp : ℝ) ≤ Real.exp sc.T →
      proper_analytic_action_data (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (algebraic_closure_Q_in_C β)] (U : ∀ β, saturation_set → ZMod (algebraic_closure_Q_in_C β)),
      (∀ β, proper_analytic_action_data (U β)) → (∀ a, measurable_wrt (U (.inl a)) T₀) → (∀ b, measurable_wrt (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ algebraic_closure_Q_in_C β ∧ (algebraic_closure_Q_in_C β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → saturation_set → ZMod ((P : ℕ) ^ sc.n), proper_analytic_action_data (fun ω β => E β ω) ∧
        ∀ β, probability_x (fun ω => E β ω ≠ real_span_lie _ (inv_apply_2 (U β)) ω) ≤ sc.τ / 4) →
      (algebraic_closure_Q_in_C (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : saturation_set → ℤ), Loc V₀ → Loc V₀' →
      probability_x (fun ω => V₀ ω ≠ inv_apply_2 X ω + u * inv_apply_2 (U (.inr j)) ω) ≤ sc.τ / 4 →
      probability_x (fun ω => V₀' ω ≠ inv_apply_2 X ω + u' * inv_apply_2 (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.good_reduction_element sc a (fun α => α.elim V₀ fun β => inv_apply_2 (U β)) x →
      w.good_reduction_element sc a (fun α => α.elim V₀' fun β => inv_apply_2 (U β)) x' →
      dist ((w.A.pl q₀).nonunit_iff_valuation_lt_one (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x)) ((w.A.pl q₀).nonunit_iff_valuation_lt_one (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x')) ≤ g.β / sc.T

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ]

def structure_morphism_data (ω : prime_weight_structure) (n : ℕ) (ε e τ : ℝ) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → saturation_set → ℤ) (x : w.A.M.F) : Prop :=
  ω.weight_exception_sum_bound ε fun P => ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), proper_analytic_action_data (fun ω α => E α ω) →
    (∀ α, probability_x (fun ω => E α ω ≠ real_span_lie _ (V α) ω) ≤ τ) → dist (w.A.field_map P x) (w.cone_module_from_family P n a E) ≤ e

end main_construction_data_additive_combinatorics_sieve

def update_add_multiple_additive_combinatorics_sieve {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → saturation_set → ZMod m) (i j : σ) (s : ZMod m) :
    σ → saturation_set → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

def sum_of_weights_over_set (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.inner_product_of_Z_up p n (b α) (b α)

def cone_sum_additive_combinatorics_sieve_3 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.lift_sum_formula p n (b α)

def sum_range_truncated_energy (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in entropy_decomposition_determinant.module_map_teichmuller.support_interval p, ((a m μ : ℝ) - c m μ)

def sum_additive_combinatorics_sieve_2 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, weighted_integral_sum_additive_combinatorics_sieve n (b α) (b α)

def sum_additive_combinatorics_sieve_3 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, single_weight_integral_sum n (b α)

def integrated_difference_real (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

end additive_combinatorics_sieve
