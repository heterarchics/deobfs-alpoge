import Proofs.sieve_bilinear_intersection_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function realizes_L exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple flow_update separates_points_by_algebra_maps)

structure algebraic_cocycle_data (A : masking_structure) (n : ℕ) where
  c₀ : ℝ
  f_is_additive : entropy_admissibility A c₀
  W : Finset A.homogeneous_prime_annihilator
  pmin : ℕ
  linear_poly_t : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ linear_poly_t
  lam : ℝ≥0
  κ : ℝ
  kappa_nonneg : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, encoding_function_type (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, full_conditions_bundle (ζ P.1) (ξ P.1) κ lam
  quadratic_fourier_condition : ℕ
  data_structure_height_bounds_and_theta_series_approximation : ℝ
  η : ℝ
  one_le : 1 ≤ quadratic_fourier_condition
  h_eta_pos_3 : 0 < η

def eval_2 {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R := ∑ l, w α l * (v l : R)
def surjective_pair_condition {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop := (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def compatible_weight_transfer {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ) (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := surjective_pair_condition φ ∧ ∀ α v, eval_2 w' α v = eval_2 w α (φ v)
def modified_weights {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R) (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev zmod_equidistribution_main (A : masking_structure) (n : ℕ) (P : A.homogeneous_prime_annihilator) (𝒜 : Type) : Type := 𝒜 → product_finite_type → ZMod ((P.1 : ℕ) ^ n)
def matrix_nonsingularity_mod_p {A : masking_structure} {𝒜 σ : Type} (P : A.homogeneous_prime_annihilator) (w : σ → 𝒜 → A.computable_with_exp_bound) : Prop := matrix_submodule_retraction (Matrix.of fun α l => P.2 (w α l))

namespace algebraic_cocycle_data
variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n)
def card : ℝ := S.W.card / A.dim
def main_arithmetic_geometry_results (y : A.M.F) : Prop := A.equivariant_module S.quadratic_fourier_condition S.data_structure_height_bounds_and_theta_series_approximation y
def entropy_bound_m : ℝ := 2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2
def sieve_constant : ℝ := 12 * (S.data_structure_height_bounds_and_theta_series_approximation + S.entropy_bound_m) / S.η
def sqrt_eight_lambda_eta : ℝ := √(8 * S.quadratic_fourier_condition * S.η)
def entropy_bound_expression (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.linear_poly_t))
def almost_every_def (m : ℝ) (q : A.homogeneous_prime_annihilator → Prop) : Prop := ∃ B : Finset A.homogeneous_prime_annihilator, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def scaled_y0 (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (P : A.homogeneous_prime_annihilator) (E : zmod_equidistribution_main A n P 𝒜) : (A.project_x P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def smooth_nonvanishing_theta_structure (Z : 𝒜 → integer_valued_function) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p
def ratfunc_eval_and_deriv_pair (P : A.homogeneous_prime_annihilator) (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) : Prop :=
  matrix_nonsingularity_mod_p P w ∧ ∀ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p → dist (A.fiber_map_x P y) (S.scaled_y0 w a P E) ≤ e
def multiplicative_homomorphism_structure (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.almost_every_def m fun P => S.ratfunc_eval_and_deriv_pair P Z w a y e p
def invariant_point_nearby (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∃ (Γ : Type) (E : product_finite_type → Γ) (x : (A.project_x P).M.F), Indep E (probabilistic_independence_bounds.prime_homogeneity_conjecture I) ∧
    (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • x = x) ∧ (∀ g : exists_renaming_subgroup, Indep (loc_rename g E) E → dist x (g • x) ≤ δ) ∧ dist (A.fiber_map_x P y) x ≤ e
def algebraic_element_condition (F : 𝒜 → integer_valued_function) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∀ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.project_x P).M.F, (∀ h : exists_renaming_subgroup, (∀ α, loc_rename h (E α) = E α) → h • x = x) ∧ dist (A.fiber_map_x P y) x ≤ e
def independent_pair_structure (I : Finset pair_index_type_entropy_decomposition_determinant) (F : 𝒜 → integer_valued_function) (g : exists_renaming_subgroup) (p m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) F E p ∧ Indep (fun ω α => loc_rename g (E α) ω) (probabilistic_independence_bounds.prime_homogeneity_conjecture I)
structure weighted_potential_structure (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → exists_renaming_subgroup) (a₀ a₁ a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : exists_renaming_subgroup) (y : A.M.F), E.ultraproduct_transfer_framework.renaming_disjoint_prop I g → S.main_arithmetic_geometry_results y → Φ y - a' * hermitian_norm y.shift_by_neg_mean ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.main_arithmetic_geometry_results y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤ a₀ * hermitian_norm y.shift_by_neg_mean + a₁ * ε
end algebraic_cocycle_data

variable {A : masking_structure} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def atom_collection (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * quadratic_form_entry σ n S.κ x y * b y
def gt_implies_trivial_gt (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ≥0) : ℝ := √(atom_collection S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
