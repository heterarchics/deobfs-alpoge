import Proofs.indexed_element_weight_transfer
import Proofs.exact_normal_sieve_structure

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula root_system_parameters sieve_parameter_context)

def G_property_transference_main_2 (X : root_system_parameters) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (boolean_formula (move_type ι V) × boolean_formula (move_type ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.holds_free_lattice_evaluation (move_type.base_change_data k) ∧ q.2.holds_free_lattice_evaluation (move_type.base_change_data k)) → 0 < η →
    ∃ (s : sieve_parameter_context) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p)
      (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (σ : ℝ) (E : seminorm_structure dep → probabilistic_independence_bounds.saturation_set → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ rel_distance_mod_p_transference_main_2 s ζ E σ ∧ ∀ q ∈ 𝒲,
        |valued_lattice.rel (eval_mod_p s ζ E σ y q.1) (eval_mod_p s ζ E σ y q.2) - rel_distance_mod_p_transference_main_2 s ζ E σ * height_data_distance p dep (s.N * σ) y q.1 q.2|
          ≤ η * rel_distance_mod_p_transference_main_2 s ζ E σ

def G_property_transference_main_3 (X : root_system_parameters) : Prop :=
  ∀ (R : ultrafilter_growth_data) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (main_structure_transference_main dep X R τ)
def G_property_transference_main_4 (X : root_system_parameters) : Prop := (∀ R : ultrafilter_growth_data, 0 < R.n → Nonempty (module_map_teichmuller.exact_normal_structure X R)) → G_property_transference_main_3 X

def G_property_transference_main_5 (X : root_system_parameters) : Prop :=
  ∀ (R : ultrafilter_growth_data) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : main_structure_transference_main dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → integer_sequences) (𝒲 : List (boolean_formula (move_type ι V) × boolean_formula (move_type ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, valid_params_structure R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.holds_free_lattice_evaluation (move_type.base_change_data k) ∧ q.2.holds_free_lattice_evaluation (move_type.base_change_data k)) → 0 < η →
    ∃ s : sieve_parameter_context, ∀ᶠ p in R.density_zero_filter_primes, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |valued_lattice.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * height_data_distance (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def G_property_transference_main_6 (X : root_system_parameters) : Prop := G_property_transference_main_2 X → G_property_transference_main_5 X

def G_toNat_extraction {ι V : Type} (Y : V → ι → integer_sequences) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat

def sieve_main_bounds (X : root_system_parameters) : Prop :=
  ∀ (R : ultrafilter_growth_data) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : main_structure_transference_main dep X R τ) (s : sieve_parameter_context)
    (k : ℕ) {V : Type} (Y : V → ι → integer_sequences) (o : V) (small : Set V) (r : rule_2 ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, valid_params_structure R τ (Y v)) → Y o = 0 → (∀ v ∈ small, vanishing_condition_transference_main R (Y v)) →
    r.S.holds_free_lattice_evaluation (move_type.base_change_data k) → (r.K o).holds_free_lattice_evaluation (fun a => a.base_change_data k ∧ a.monotone_predicate_le small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (transcendental_witness.fin (G_toNat_extraction Y r.z f.ϖ)).base_change_data R ∧
      0 < (transcendental_witness.fin (G_toNat_extraction Y r.z f.ϖ)).depth R ∧ 2 * (transcendental_witness.fin (G_toNat_extraction Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (transcendental_witness.fin (G_toNat_extraction Y r.z f.ϖ)).places_are_coprime R (.fin (G_toNat_extraction Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (transcendental_witness.fin (G_toNat_extraction Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        valued_lattice.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (transcendental_witness.fin (G_toNat_extraction Y r.z f.ϖ)).depth R * f.g *
        (valued_lattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          valued_lattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum

def G_property_transference_main_8 (T : problem_data) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.rule_inequality p N y fun v l => one_le_pow_2 (y v l) / J
def G_property_transference_main_9 (T : problem_data) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ one_le_pow_2 (M i) ≤ T.k * J i) → ∃ i, G_property_transference_main_8 T (J i) (y i) (M i)

def bad_point_implication_chain (X : root_system_parameters) : Prop := G_property_transference_main_3 X → G_property_transference_main_5 X → sieve_main_bounds X → ∀ T : problem_data, T.problem_valid → G_property_transference_main_9 T

end bounded_height_framework.G
