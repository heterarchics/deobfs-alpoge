import Proofs.indexed_element_weight_transfer
import Proofs.exact_normal_sieve_structure

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting bounded_poly_property ultrafilter_limit_structure_reduction_valuation_roth)

def G_property_transference_main_2 (X : bounded_poly_property) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (galois_setting (move_type ι V) × galois_setting (move_type ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k) ∧ q.2.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k)) → 0 < η →
    ∃ (s : ultrafilter_limit_structure_reduction_valuation_roth) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p)
      (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (σ : ℝ) (E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ rel_distance_mod_p_transference_main_2 s ζ E σ ∧ ∀ q ∈ 𝒲,
        |valued_lattice.rel (eval_mod_p s ζ E σ y q.1) (eval_mod_p s ζ E σ y q.2) - rel_distance_mod_p_transference_main_2 s ζ E σ * height_data_distance p dep (s.N * σ) y q.1 q.2|
          ≤ η * rel_distance_mod_p_transference_main_2 s ζ E σ

def G_property_transference_main_3 (X : bounded_poly_property) : Prop :=
  ∀ (R : ultrafilter_growth_data) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (main_structure_transference_main dep X R τ)
def G_property_transference_main_4 (X : bounded_poly_property) : Prop := (∀ R : ultrafilter_growth_data, 0 < R.n → Nonempty (module_map_teichmuller.exact_normal_structure X R)) → G_property_transference_main_3 X

def G_property_transference_main_5 (X : bounded_poly_property) : Prop :=
  ∀ (R : ultrafilter_growth_data) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : main_structure_transference_main dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → integer_sequences) (𝒲 : List (galois_setting (move_type ι V) × galois_setting (move_type ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, pos_def_separated_adjoint_bounded R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k) ∧ q.2.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k)) → 0 < η →
    ∃ s : ultrafilter_limit_structure_reduction_valuation_roth, ∀ᶠ p in R.density_zero_filter_primes, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |valued_lattice.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * height_data_distance (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def G_property_transference_main_6 (X : bounded_poly_property) : Prop := G_property_transference_main_2 X → G_property_transference_main_5 X

def G_toNat_extraction {ι V : Type} (Y : V → ι → integer_sequences) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat

def sieve_main_bounds (X : bounded_poly_property) : Prop :=
  ∀ (R : ultrafilter_growth_data) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : main_structure_transference_main dep X R τ) (s : ultrafilter_limit_structure_reduction_valuation_roth)
    (k : ℕ) {V : Type} (Y : V → ι → integer_sequences) (o : V) (small : Set V) (r : rule_2 ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, pos_def_separated_adjoint_bounded R τ (Y v)) → Y o = 0 → (∀ v ∈ small, vanishing_condition_transference_main R (Y v)) →
    r.S.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k) → (r.K o).holds_free_lattice_evaluation (fun a => a.density_condition_good_points_density k ∧ a.closure_under_ops_analytic_closure_operations small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).density_condition_good_points_density R ∧
      0 < (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).depth R ∧ 2 * (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).preserves_linear_independence_valuative_field_extensions R (.fin (G_toNat_extraction Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        valued_lattice.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (place_type_measure_minkowski_constructions.fin (G_toNat_extraction Y r.z f.ϖ)).depth R * f.g *
        (valued_lattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          valued_lattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum

def G_property_transference_main_8 (T : problem_data) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.rule_inequality p N y fun v l => iterate_F_R (y v l) / J
def G_property_transference_main_9 (T : problem_data) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ iterate_F_R (M i) ≤ T.k * J i) → ∃ i, G_property_transference_main_8 T (J i) (y i) (M i)

def bad_point_implication_chain (X : bounded_poly_property) : Prop := G_property_transference_main_3 X → G_property_transference_main_5 X → sieve_main_bounds X → ∀ T : problem_data, T.problem_valid → G_property_transference_main_9 T

end bounded_height_framework_2.G
