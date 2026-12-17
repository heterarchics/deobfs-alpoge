module

public import Proofs.place_type_minkowski
public import Proofs.good_point_variance
public import Proofs.probabilistic_covering_selection

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
export _root_.entropy_decomposition_determinant.measure_minkowski_constructions (exists_renaming_subgroup inner_product_of_Z_up tag_of lift_sum_formula)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

section higher_structure_transfer
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}
open Classical in
def mackey_point_evaluation [Infinite K] (hM : M.lift_sum_formula = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k, (∀ v, D.g v = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (N v)) ∧ D.z = z then (h.choose.h hM).box_sum_over_finite_set s else 0
open Classical in
def mackey_prime_characteristic [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  probabilistic_independence_bounds.limit_of_frobenius_twists p (Finset.univ.image N) (Function.extend N z 0) s
def projective_three_points (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def real_cast_bound_at_level (ρ : ℕ) (x : M.F) : M.F := (x.quantize_step 1 0 one_pos).is_rat_trunc ρ
def scaled_ker_projection (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) {Γ : Type} (Z : saturation_set → Γ) : W.M.F := l • W.F (path_x.F (Setoid.ker Z))
end higher_structure_transfer

variable {p : ℕ} [Fact p.Prime] [NeZero p]
def embed_zmod_to_algebraic_closure (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
def reduce_mod_p_measure_minkowski_constructions {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

def greedy_basis_inductive (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → saturation_set → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

structure minkowski_functional_axioms {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} (ζ : greedy_basis_inductive W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) a b,
    proper_analytic_action_data (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) (t : ℝ≥0) a,
    proper_analytic_action_data (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) a b, proper_analytic_action_data (fun ω α => E α ω) →
    normed_smul_metric_space.fin_sum_inclusion (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → saturation_set → ZMod (p ^ n)) (i : τ ↪ σ) a,
    proper_analytic_action_data (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  r_equivariance_under_sl2z : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) a (g : exists_renaming_subgroup),
    proper_analytic_action_data (fun ω α => E α ω) → g • ζ E a = ζ (fun α => loc_action g (E α)) a
  apply_equiv_x : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → proper_analytic_action_data (fun ω α => E α ω) → (∀ m, tag_of (fun j => a (α, j)) m ≤ tag_of (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  indep_zmod_bound : ∀ {Δ : Type} (E : saturation_set → ZMod (p ^ n)) (Z : saturation_set → Δ) (f : Δ → ZMod (p ^ n)) a, proper_analytic_action_data E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ scaled_ker_projection W l Z = ζ (fun _ : Unit => E) a ⊞₂ scaled_ker_projection W l Z
  mod : ∀ (E E' : saturation_set → ZMod (p ^ n)) a, proper_analytic_action_data E → proper_analytic_action_data E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(probabilistic_independence_bounds.H fun ω => E ω - E' ω)
  indep_measure_bound : ∀ {Δ : Type} (E : saturation_set → ZMod (p ^ n)) (Z : saturation_set → Δ) a, proper_analytic_action_data E → Indep E Z →
    normed_smul_metric_space.fin_sum_inclusion (ζ (fun _ : Unit => E) a) (scaled_ker_projection W 1 fun ω => (E ω, Z ω)) = lift_sum_formula n κ₁ fun j => a ((), j)
  relation_implies_domain_membership : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) a,
    proper_analytic_action_data (fun ω α => E α ω) → probabilistic_independence_bounds.step_in_unit_submodule W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) (Z : saturation_set → Δ) a b
    (y y' : W.M.F), proper_analytic_action_data (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → probabilistic_independence_bounds.good_point_definition W Z y → probabilistic_independence_bounds.good_point_definition W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) a,
    proper_analytic_action_data (fun ω α => E α ω) → (ζ E a).step_mean = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) a (A : ℝ≥0),
    proper_analytic_action_data (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).is_rat_trunc A)) ^ 2 ≤ 3 * normed_smul_metric_space.p_adic_norm_formula (ζ E a) ^ 4

def minkowski_lower_bound_condition {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} (ζ : greedy_basis_inductive W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → saturation_set → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    proper_analytic_action_data (fun ω α => E α ω) → Function.Injective (fun v => reduce_mod_p_measure_minkowski_constructions (N v)) → IsUnit β → s * reduce_mod_p_measure_minkowski_constructions β = reduce_mod_p_measure_minkowski_constructions χ →
    k * normed_smul_metric_space.p_adic_norm_formula (ζ E a) ^ 2 - (lift_sum_formula n κ (fun j => a (α, j)) - lift_sum_formula n κ fun j => a (γ, j)) - e ≤
      normed_smul_metric_space.fin_sum_inclusion (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (embed_zmod_to_algebraic_closure s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

def scaled_indicator {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n η Λ} (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) : greedy_basis_inductive W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2) * (probabilistic_independence_bounds.lo η q.2.1).toNNReal

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions
