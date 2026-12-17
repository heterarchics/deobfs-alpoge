module

public import Proofs.alg_closed_root_existence
public import Proofs.empty_module_12
public import Proofs.dense_data_automorphic

@[expose] public section

open Filter Topology MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

section combinatorial_structure_probabilistic_independence_bounds_2
variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p)
def admissible_pair_probabilistic_independence_bounds {Γ : Type} (Z : product_finite_type → Γ) (y : W.M.F) : Prop := step_in_unit_submodule W y ∧ stabilizer_of_fixed_point Z y
structure combinatorial_structure_probabilistic_independence_bounds_2 (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → product_finite_type → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) → W.M.F
  construction_additive : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a b,
    uniform_random_variable (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  construction_scalar_mul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) (t : ℝ≥0) a,
    uniform_random_variable (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a b, uniform_random_variable (fun ω α => E α ω) →
    inner_product_form (comb E a) (comb E b) = ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * eval_option_pl_u η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → product_finite_type → ZMod (p ^ n)) (i : τ ↪ σ) a,
    uniform_random_variable (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  r_equivariance_under_sl2z : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (g : equiv_relabeling_as_monodromy_matrix),
    uniform_random_variable (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  span_extension_criterion_span_transcendence_basis_valuation : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → product_finite_type → ZMod (p ^ n)) a,
    uniform_random_variable (fun ω α => E α ω) → uniform_random_variable (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  upper_unipotent_3x3 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (α γ : σ) (β : (ZMod (p ^ n))ˣ)
    (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → uniform_random_variable (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = comb E a
  indep_zmod_bound : ∀ {Δ : Type} (E : product_finite_type → ZMod (p ^ n)) (Z : product_finite_type → Δ) (κ : Δ → ZMod (p ^ n)) a (ϱ : ℝ≥0),
    uniform_random_variable E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • kernel_quotient_path_construction W Z = comb (fun _ : Unit => E) a ⊞₂ ϱ • kernel_quotient_path_construction W Z
  mass : ∀ (E : product_finite_type → ZMod (p ^ n)) a, uniform_random_variable E →
    inner_product_form (comb (fun _ : Unit => E) a) (kernel_quotient_path_construction W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * eval_option_pl_u η
  independence_bound : ∀ {Δ : Type} (E : product_finite_type → ZMod (p ^ n)) (Z : product_finite_type → Δ) a, uniform_random_variable E → Indep E Z →
    inner_product_form (comb (fun _ : Unit => E) a) (kernel_quotient_path_construction W fun ω => (E ω, Z ω)) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * eval_option_pl_u η
  relation_implies_domain_membership : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a,
    uniform_random_variable (fun ω α => E α ω) → step_in_unit_submodule W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) (Z : product_finite_type → Δ) a b
    (y y' : W.M.F), uniform_random_variable (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → admissible_pair_probabilistic_independence_bounds W Z y → admissible_pair_probabilistic_independence_bounds W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : product_finite_type → ZMod (p ^ n)) (Z : product_finite_type → Δ) a (y : W.M.F), uniform_random_variable E → Loc Z → admissible_pair_probabilistic_independence_bounds W Z y →
    0 ≤ inner_product_form (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (k : ℕ),
    uniform_random_variable (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).C_measure_equals ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).C_measure_equals ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm_from_origin (comb E a) ^ (2 * k)
  coprime_cube_multiple_existence : ∀ (E E' : product_finite_type → ZMod (p ^ n)) a (ϱ : ℝ≥0), uniform_random_variable E → uniform_random_variable E' → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤ 4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a,
    uniform_random_variable (fun ω α => E α ω) → (comb E a).step_mean = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (β : σ → (ZMod (p ^ n))ˣ),
    uniform_random_variable (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

variable {W}
open Classical in
def combinatorial_structure_probabilistic_independence_bounds_2.product_over_j {n η Λ} (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (s : OnePoint (ZMod p)) :
    W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod p) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0
open Classical in
def combinatorial_structure_probabilistic_independence_bounds_2.variance_and_distance_property {n η Λ} (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)),
    uniform_random_variable (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := limit_of_frobenius_twists p (N.map (onepoint_embedding_zmodp_to_k p))
      (fun v => (lo η l).toNNReal • 𝒥.product_over_j l j E₁ E₂ (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s)
    norm_from_origin h ^ 2 = N.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * eval_option_pl_u η - 2 * N.card * lo η l * (hi_embedding η l - lo η l) +
      (hi_embedding η l ^ 2 - lo η l ^ 2) ∧
    dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.product_over_j l j E₁ E₂ s) ^ 2 = hi_embedding η l ^ 2 - lo η l ^ 2
end combinatorial_structure_probabilistic_independence_bounds_2

end entropy_decomposition_determinant.probabilistic_independence_bounds
