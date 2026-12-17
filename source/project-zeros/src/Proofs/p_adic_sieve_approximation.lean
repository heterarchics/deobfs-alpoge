module

public import Proofs.additive_combinatorics_sieve_11
public import Proofs.modular_approximation_bounds
public import Proofs.p_adic_cone_construction
public import Proofs.weighted_integral_cone

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

def main_separation_property : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, decreasing_truncated_sequence_prop sc.n (a α)) → (∀ α, g.consistent_weighting (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (scaled_power_matrix lo hi : ℝ), g.β ≤ scaled_power_matrix → scaled_power_matrix ≤ g.β * sc.T ^ 2 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 →
      hi / lo ≤ q₀ * (1 - 1 / sc.T) →
      (∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ) →
      (∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
        g.β / sc.T ^ 2 ≤ scaled_power_matrix * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
        scaled_power_matrix * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ) →
    ∀ (N : ℕ) [NeZero N] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (X : product_finite_type → ZMod N) (T₀ : product_finite_type → witt_vector_root_data) (T₁ : product_finite_type → hp_decomp),
      (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp sc.T → (Fintype.card hp_decomp : ℝ) ≤ Real.exp sc.T →
      uniform_random_variable (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (reindexed_Q : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (reindexed_Q β)] (U : ∀ β, product_finite_type → ZMod (reindexed_Q β)),
      (∀ β, uniform_random_variable (U β)) → (∀ a, measurable_wrt (U (.inl a)) T₀) → (∀ b, measurable_wrt (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ reindexed_Q β ∧ (reindexed_Q β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω β => E β ω) ∧
        ∀ β, probability_x (fun ω => E β ω ≠ slice_by_fixed_q _ (lift_vec_to_O (U β)) ω) ≤ sc.τ / 4) →
      (reindexed_Q (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : product_finite_type → ℤ), Loc V₀ → Loc V₀' →
      probability_x (fun ω => V₀ ω ≠ lift_vec_to_O X ω + u * lift_vec_to_O (U (.inr j)) ω) ≤ sc.τ / 4 →
      probability_x (fun ω => V₀' ω ≠ lift_vec_to_O X ω + u' * lift_vec_to_O (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.good_reduction_element sc a (fun α => α.elim V₀ fun β => lift_vec_to_O (U β)) x →
      w.good_reduction_element sc a (fun α => α.elim V₀' fun β => lift_vec_to_O (U β)) x' →
      dist ((w.A.pl q₀).base_point (scaled_power_matrix.toNNReal • x)) ((w.A.pl q₀).base_point (scaled_power_matrix.toNNReal • x')) ≤ g.β / sc.T

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ]

def approximation_property_def_field_sieve_construction (ω : prime_weight_structure) (n : ℕ) (ε e τ : ℝ) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → product_finite_type → ℤ) (x : w.A.M.F) : Prop :=
  ω.weight_exception_sum_bound ε fun P => ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ n), uniform_random_variable (fun ω α => E α ω) →
    (∀ α, probability_x (fun ω => E α ω ≠ slice_by_fixed_q _ (V α) ω) ≤ τ) → dist (w.A.field_map P x) (w.cone_module_from_family P n a E) ≤ e

end main_construction_data_additive_combinatorics_sieve

def update_add_multiple_additive_combinatorics_sieve {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → product_finite_type → ZMod m) (i j : σ) (s : ZMod m) :
    σ → product_finite_type → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

def cone_sum_additive_combinatorics_sieve_2 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.cross_sum_p_adic p n (b α) (b α)

def cone_sum_additive_combinatorics_sieve_3 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.top_val p n (b α)

def sum_range_truncated_energy (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, ((a m μ : ℝ) - c m μ)

def sum_additive_combinatorics_sieve_2 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, weighted_integral_sum_additive_combinatorics_sieve n (b α) (b α)

def sum_additive_combinatorics_sieve_3 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, single_weight_integral_sum n (b α)

def integrated_difference_real (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

end additive_combinatorics_sieve
