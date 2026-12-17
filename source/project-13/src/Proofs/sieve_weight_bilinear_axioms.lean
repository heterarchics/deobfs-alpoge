import Proofs.box_axioms_sieve

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)

structure algebraic_cocycle_data (A : masking_structure) (n : ℕ) where
  c₀ : ℝ
  f_is_additive : entropy_admissibility A c₀
  W : Finset A.pair_type_of_A_F
  pmin : ℕ
  linear_poly_t : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ linear_poly_t
  lam : ℝ≥0
  κ : ℝ
  kappa_nonneg : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, morphism_family_type (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, full_conditions_bundle (ζ P.1) (ξ P.1) κ lam
  quadratic_fourier_condition : ℕ
  hensel_lift_main : ℝ
  η : ℝ
  one_le : 1 ≤ quadratic_fourier_condition
  h_eta_pos_3 : 0 < η

def submodule_x {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R :=
  ∑ l, w α l * (v l : R)
def surjective_pair_condition {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop :=
  (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def compatible_weight_pair {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
    (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := surjective_pair_condition φ ∧ ∀ α v, submodule_x w' α v = submodule_x w α (φ v)
def extend_weight_by_correction {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R)
    (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev zmod_equidistribution_main (A : masking_structure) (n : ℕ) (P : A.pair_type_of_A_F) (𝒜 : Type) : Type := 𝒜 → product_finite_type → ZMod ((P.1 : ℕ) ^ n)
def polynomial_vanishes_on_weight_matrix {A : masking_structure} {𝒜 σ : Type} (P : A.pair_type_of_A_F) (w : σ → 𝒜 → A.computable_with_exp_bound) : Prop :=
  matrix_submodule_retraction (Matrix.of fun α l => P.2 (w α l))

namespace algebraic_cocycle_data
variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n)
def card : ℝ := S.W.card / A.dim
def main_arithmetic_geometry_results (y : A.M.F) : Prop := A.equivariant_module S.quadratic_fourier_condition S.hensel_lift_main y
def entropy_bound_m : ℝ := 2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2
def sieve_constant : ℝ := 12 * (S.hensel_lift_main + S.entropy_bound_m) / S.η
def sqrt_eight_lambda_eta : ℝ := √(8 * S.quadratic_fourier_condition * S.η)
def entropy_bound_expression (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.linear_poly_t))
def almost_every_def (m : ℝ) (q : A.pair_type_of_A_F → Prop) : Prop :=
  ∃ B : Finset A.pair_type_of_A_F, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def scaled_y0 (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (P : A.pair_type_of_A_F) (E : zmod_equidistribution_main A n P 𝒜) : (A.project_x P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def good_tuple_structure_truncated_gauge_approximation (Z : 𝒜 → integer_valued_function) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p
def approximation_property_sieve_approximation_properties_3 (P : A.pair_type_of_A_F) (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p : ℝ) : Prop :=
  polynomial_vanishes_on_weight_matrix P w ∧ ∀ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p →
      dist (A.fiber_map_x P y) (S.scaled_y0 w a P E) ≤ e
def multiplicative_homomorphism_structure (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.almost_every_def m fun P => S.approximation_property_sieve_approximation_properties_3 P Z w a y e p
def bounded_by_product_decomp (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∃ (Γ : Type) (E : product_finite_type → Γ) (x : (A.project_x P).M.F), Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
    (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • x = x) ∧ (∀ g : exists_renaming_subgroup, Indep (loc_rename g E) E → dist x (g • x) ≤ δ) ∧
        dist (A.fiber_map_x P y) x ≤ e
def symmetric_fixed_point_exists (F : 𝒜 → integer_valued_function) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∀ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.project_x P).M.F, (∀ h : exists_renaming_subgroup, (∀ α, loc_rename h (E α) = E α) → h • x = x) ∧ dist (A.fiber_map_x P y) x ≤ e
def independent_pair_structure (I : Finset pair_index_type_entropy_decomposition_determinant) (F : 𝒜 → integer_valued_function) (g : exists_renaming_subgroup) (p m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) F E p ∧
      Indep (fun ω α => loc_rename g (E α) ω) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)
structure box_convex_invariant_bound_structure (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → exists_renaming_subgroup) (a₀ a₁ a' μ : ℝ) :
    Prop where
  box : ∀ y z : A.M.F, S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : exists_renaming_subgroup) (y : A.M.F), E.ultraproduct_transfer_framework.disjoint_renaming_exists I g → S.main_arithmetic_geometry_results y → Φ y - a' * norm_from_origin y.shift_by_neg_mean ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.main_arithmetic_geometry_results y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤
      a₀ * norm_from_origin y.shift_by_neg_mean + a₁ * ε
end algebraic_cocycle_data

variable {A : masking_structure} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def atom_collection (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * inner_product_of_up_maps_formula σ n S.κ x y * b y
def weighted_distance (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(atom_collection S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
