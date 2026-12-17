module

public import Proofs.normed_lattice_inner_product
public import Proofs.ultrafilter_growth

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

inductive transcendental_witness
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def transcendental_witness.u : transcendental_witness → ℕ → ℕ | .fin u => u | .inf u => u
def transcendental_witness.summand_weight : transcendental_witness → integer_sequences | .fin u => ring_hom_agreement_on_vanishing_elements u | .inf _ => 1
def transcendental_witness.four_point_cayley_matrix : transcendental_witness → indexed_integer_family_abbrev → indexed_integer_family_abbrev → indexed_integer_family_abbrev
  | .fin u, X, Y => X + ring_hom_agreement_on_vanishing_elements u • Y
  | .inf u, X, Y => ring_hom_agreement_on_vanishing_elements u • X + Y
noncomputable def transcendental_witness.depth (R : ultrafilter_growth_data) (𝔭 : transcendental_witness) : ℝ := R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (𝔭.u i)
def transcendental_witness.base_change_data (R : ultrafilter_growth_data) (𝔭 : transcendental_witness) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def transcendental_witness.places_are_coprime (R : ultrafilter_growth_data) : transcendental_witness → transcendental_witness → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def inner_product_of_Z_up (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
def lift_sum_formula (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def tag_of {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def interleave_condition {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, tag_of a' l ≤ tag_of a l ∧ tag_of a l ≤ tag_of a' l + 1 ∧ tag_of a (l + 1) ≤ tag_of a' l

structure cone_framework (R : ultrafilter_growth_data) where
  X : Type
  [cone : normed_lattice_class X]
  [act : MulAction ideal_saturation_main_theorems X]
  smul_add_distributive : ∀ (g : ideal_saturation_main_theorems) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  smul_commute : ∀ (g : ideal_saturation_main_theorems) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  smul_preserves_distance : ∀ (g : ideal_saturation_main_theorems) (x y : X), fin_sum_inclusion (g • x) (g • y) = fin_sum_inclusion x y
  D : X → ℝ
  D_nonneg_witness_weighted_valuation : ∀ x, 0 ≤ D x
  D_smul_eq : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  depth_group_smul_eq : ∀ (g : ideal_saturation_main_theorems) x, D (g • x) = D x
  D_lower_semicontinuous : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  clip_bdd_bound : ∀ A x, clip A x ∈ bdd (2 * A)
  trunc_D_le : ∀ A x, D (clip A x) ≤ D x
  truncation_op_monotone : ∀ A x, p_adic_norm_formula (clip A x) ≤ p_adic_norm_formula x
  trunc_tendsto : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  kappa_pos_2 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → indexed_integer_family_abbrev) → (σ × Fin R.n → ℝ≥0) → X
  K_operator_as_linear_combination : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev), (∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) → R.modular_asymptotic_boundedness Z →
    ∃ c : bilinear_embedding_structure X (σ × Fin R.n) (inner_product_of_Z_up σ R.n κ), c.comb = K Z
  entropy_invariant_under_embedding_reindex : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → indexed_integer_family_abbrev) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) → R.modular_asymptotic_boundedness Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  entropy_scalar_mul_commutes : ∀ {σ : Type} [Fintype σ] (Z : σ → indexed_integer_family_abbrev) (g : ideal_saturation_main_theorems) a, (∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  entropy_local_equivalence_invariance : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → indexed_integer_family_abbrev) a, (∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.disagreement_measure_negligible (Z α) (Z' α)) → K Z a = K Z' a
  entropy_update_invariance : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) (α γ : σ) (β χ : integer_sequences) a, α ≠ γ →
    (∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z) → R.modular_asymptotic_boundedness Z → R.subexponential_growth_ultrafilter_limit_independence β → R.subexponential_growth_ultrafilter_limit_independence χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.equidistribution_bound_probabilistic_independence_bounds (β • Z α + χ • Z γ) z) → (∀ l, tag_of (fun j => a (α, j)) l ≤ tag_of (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  entropy_single_family_bound : ∀ (Z : indexed_integer_family_abbrev) z (a : Fin R.n → ℝ≥0), R.equidistribution_bound_probabilistic_independence_bounds Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ lift_sum_formula R.n κ a * R.weight_function_sieve_bilinear_intersection_axioms z
  B : transcendental_witness → Type
  [power_bound_formula : ∀ 𝔭, MetricSpace (B 𝔭)]
  [inverse_jacobian_column : ∀ 𝔭, katet_metric_space (B 𝔭)]
  [mem_bot_filter : ∀ 𝔭, MulAction ideal_saturation_main_theorems (B 𝔭)]
  [identity_in_set : ∀ 𝔭, IsIsometricSMul ideal_saturation_main_theorems (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  eval_right_branch : ∀ 𝔭, X → B 𝔭 → ℝ
  nu_equivariant : ∀ 𝔭 (g : ideal_saturation_main_theorems) x, 𝔭.base_change_data R → ν 𝔭 (g • x) = g • ν 𝔭 x
  lipschitz_2 : ∀ 𝔭 x y, 𝔭.base_change_data R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  dist_eq_norm_origin : ∀ 𝔭 x, 𝔭.base_change_data R → dist (ν 𝔭 x) (ν 𝔭 0) = p_adic_norm_formula x
  bilinear_form_is_continuous : ∀ 𝔭 x, 𝔭.base_change_data R → katet_metric_space.midpoint_convex_function (eval_right_branch 𝔭 x)
  bilinear_form_vanishes_at_origin : ∀ 𝔭 x, 𝔭.base_change_data R → eval_right_branch 𝔭 x (ν 𝔭 0) = 0
  b_scales_linearly : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.base_change_data R → eval_right_branch 𝔭 (t • x) p = t * eval_right_branch 𝔭 x p
  h_b_invariant : ∀ 𝔭 (g : ideal_saturation_main_theorems) x p, 𝔭.base_change_data R → eval_right_branch 𝔭 (g • x) (g • p) = eval_right_branch 𝔭 x p
  bilinear_lipschitz_bound : ∀ 𝔭 x y p q, 𝔭.base_change_data R → (eval_right_branch 𝔭 x p - eval_right_branch 𝔭 y p) - (eval_right_branch 𝔭 x q - eval_right_branch 𝔭 y q) ≤ dist x y * dist p q
  inner_product_inequality_bound : ∀ 𝔭 x z, 𝔭.base_change_data R → fin_sum_inclusion x z ≤ eval_right_branch 𝔭 x (ν 𝔭 z)
  dist_sq_bound : ∀ 𝔭 x p, 𝔭.base_change_data R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + p_adic_norm_formula x ^ 2 - 2 * eval_right_branch 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → transcendental_witness) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).base_change_data R) →
    Pairwise (fun a a' => (𝔭 a).places_are_coprime R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * eval_right_branch _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * eval_right_branch _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * eval_right_branch _ (x ⊞ z) (p a)
  finite_product_vn_bound : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (transcendental_witness.fin fun i => ∏ P ∈ Ps i, P).base_change_data R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e

attribute [instance] cone_framework.cone cone_framework.act cone_framework.power_bound_formula cone_framework.inverse_jacobian_column cone_framework.mem_bot_filter cone_framework.identity_in_set

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)

def ζ (t : ℝ≥0) (Z : indexed_integer_family_abbrev) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def total_scale : ℝ := R.n * W.κ
def to_lex_ordering (𝔭 : transcendental_witness) (z x : W.X) : ℝ := W.eval_right_branch 𝔭 z (W.ν 𝔭 x) - fin_sum_inclusion x z
def sieve_construction_estimates (𝔭 : transcendental_witness) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.to_lex_ordering 𝔭 z x = 0
def range_isometry_property (𝔭 : transcendental_witness) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → indexed_integer_family_abbrev) z, R.indexed_family_independence Z z → (∀ α, z α ∈ 𝔖) → W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))
def matrix_reduction_relation (𝔭 : transcendental_witness) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) z (α γ : σ) a, α ≠ γ → R.indexed_family_independence Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.summand_weight • Z γ)) a) = W.ν 𝔭 (W.K Z a)

def step_condition (𝔭 : transcendental_witness) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.sequence_growth_bounds (z α)) ∧ ∀ α < r, W.matrix_reduction_relation 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.summand_weight i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def good_function_structure_probabilistic_independence_bounds (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.range_isometry_property (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → indexed_integer_family_abbrev) z, R.indexed_family_independence Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.sieve_construction_estimates (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.matrix_reduction_relation (.fin P) 𝔖 w w'

structure geometric_data where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (transcendental_witness.fin (u a)).base_change_data R
  disjoint_spans_preserved : Pairwise fun a a' => (transcendental_witness.fin (u a)).places_are_coprime R (.fin (u a'))
  nonsingular_derivative_elliptic : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  depth_dist_bound : ∀ a, (transcendental_witness.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def geometric_data.power_param {W : cone_framework R} (τ : W.geometric_data) (x : W.X) : ℝ :=
  ∑ a, (transcendental_witness.fin (τ.u a)).depth R * W.eval_right_branch _ x (τ.pt a)
noncomputable def geometric_data.bound {W : cone_framework R} (τ : W.geometric_data) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end cone_framework

structure main_structure_measure_minkowski_constructions (R : ultrafilter_growth_data) (a b c : ℕ → ℕ) extends cone_framework R where
  C_expression : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) z (α γ : σ) w (𝔭 : transcendental_witness), α ≠ γ →
    R.indexed_family_independence Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.base_change_data R →
    interleave_condition (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ low_level_map_evaluation_maps_and_complement_decomposition_3, R.equidistribution_bound_probabilistic_independence_bounds (𝔭.four_point_cayley_matrix (Z α) (Z γ)) low_level_map_evaluation_maps_and_complement_decomposition_3) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.four_point_cayley_matrix (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (p_adic_norm_formula (K Z w) ^ 2 - (lift_sum_formula R.n κ (fun j => w (α, j)) - lift_sum_formula R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * tocone_framework.eval_right_branch 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.holds_for_small_eta i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.density_zero_filter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      tocone_framework.good_function_structure_probabilistic_independence_bounds 𝔖 P
  defect_bound_inequality : ∀ (τ : tocone_framework.geometric_data) x, -D x + τ.power_param x ≤ τ.bound * p_adic_norm_formula x
  S : X → X → X → ℝ
  size_triangle_inequality_bounded_linear_combination_extremality : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  pair_interaction_sum : (ℕ → ℕ) → X → X → ℝ
  valuation_weight_function_infinite_case : X → X → ℝ
  power_factorization_of : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (transcendental_witness.fin u).base_change_data R →
    (transcendental_witness.fin v').depth R = 0 → R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    pair_interaction_sum v y z = (transcendental_witness.fin u).depth R * tocone_framework.eval_right_branch _ y (ν (.fin u) ((r : ℝ≥0) • z))
  zero_depth_implies_zero : ∀ v y z, (transcendental_witness.fin v).depth R = 0 → R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements v) → pair_interaction_sum v y z = 0
  depth_scaling_identity : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (transcendental_witness.inf u).base_change_data R →
    R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (c i / a i)) = ξ * (transcendental_witness.inf u).depth R →
    valuation_weight_function_infinite_case y z = (transcendental_witness.inf u).depth R * tocone_framework.eval_right_branch _ y (ν (.inf u) (ξ • z))
  lipschitz_bound_witness_weighted_valuation : ∀ v y z y' z', R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements v) → pair_interaction_sum v y z - pair_interaction_sum v y' z' ≤
    (transcendental_witness.fin v).depth R * (dist y y' * p_adic_norm_formula z + p_adic_norm_formula y' * dist z z')
  derivation_approximation_framework : ∀ (τ : tocone_framework.geometric_data) (A₀ A₁ : ℝ≥0) (z₀ z₁ gamma_in_level3_implies y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → gamma_in_level3_implies ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.power_param y + pair_interaction_sum a y z₀ + pair_interaction_sum b y z₁ + pair_interaction_sum c y gamma_in_level3_implies + valuation_weight_function_infinite_case y z₀ ≤
      (transcendental_witness.fin c).depth R * (p_adic_norm_formula y * (S z₀ z₁ gamma_in_level3_implies + p_adic_norm_formula y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.power_param z₀) + (D z₁ - τ.power_param z₁) + (D gamma_in_level3_implies - τ.power_param gamma_in_level3_implies)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  main_inequality_bound_witness_weighted_valuation : ∀ (Z : Fin 2 → indexed_integer_family_abbrev) z, R.indexed_family_independence Z z → (∀ α, 0 < R.weight_function_sieve_bilinear_intersection_axioms (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (tocone_framework.ζ 1 (Z 0)) (tocone_framework.ζ 1 (Z 0 + Z 1)) (tocone_framework.ζ 1 (Z 1)) ^ 2))

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)

structure theta_structure_torus_fourier_theta_series (R : ultrafilter_growth_data) where
  σ : Type
  [fintype_inst : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [decidable_eq : DecidableEq ι]
  fromBlocks_2 : σ → ι
  Z : σ → indexed_integer_family_abbrev
  z : σ → ℕ → ℝ
  t : ι → ℝ
  good_state_pos : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => fromBlocks_2 α = k).card ≤ 2
  indexed_family_indep : ∀ k, R.indexed_family_independence (fun α : {α // fromBlocks_2 α = k} => Z α) fun α => z α
  divisor_valuation_pos : ∀ α, 0 < R.weight_function_sieve_bilinear_intersection_axioms (z α)
  equiv_extension_preserves_injectivity : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements (Q k)) ∧ (transcendental_witness.fin (Q k)).depth R < t k) →
    R.modular_uniform_product Z fun α => Q (fromBlocks_2 α)
attribute [instance] theta_structure_torus_fourier_theta_series.fintype_inst theta_structure_torus_fourier_theta_series.fι theta_structure_torus_fourier_theta_series.decidable_eq
noncomputable def transfer_structure_linear_algebra_transfer (d : theta_structure_torus_fourier_theta_series R) (x : W.X) : ℝ :=
  ∑ k, d.t k * fin_sum_inclusion x (W.K (fun α : {α // d.fromBlocks_2 α = k} => d.Z α) fun p => top R.n 1 p.2)

end main_structure_measure_minkowski_constructions

noncomputable def unit_sum_mod_p (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def scaled_sqrt_expression (n r : ℕ) : ℝ := 3 * √(8 * unit_sum_mod_p n r + 4 * unit_sum_mod_p n r ^ 2)

end entropy_decomposition_determinant.measure_minkowski_constructions
