import Proofs.sieve_bilinear_intersection_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple flow_update good_element_structure_valuation_integral_closure_convergence)

structure algebraic_cocycle_data (A : masking_structure) (n : ℕ) where
  c₀ : ℝ
  f_prime_additive : entropy_admissibility A c₀
  W : Finset A.e7_structure
  pmin : ℕ
  linear_poly_t : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ linear_poly_t
  lam : ℝ≥0
  κ : ℝ
  kappa_nonneg : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, encoding_function_type (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, full_conditions_bundle (ζ P.1) (ξ P.1) κ lam
  cubic_rational_function_identity : ℕ
  data_structure_height_bounds_and_theta_series_approximation : ℝ
  η : ℝ
  one_le : 1 ≤ cubic_rational_function_identity
  h_eta_pos_3 : 0 < η

def four_point_cayley_matrix {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R := ∑ l, w α l * (v l : R)
def surjective_pair_condition {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop := (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def compatible_weight_transfer {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ) (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := surjective_pair_condition φ ∧ ∀ α v, four_point_cayley_matrix w' α v = four_point_cayley_matrix w α (φ v)
def modified_weights {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R) (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev zmod_equidistribution_main (A : masking_structure) (n : ℕ) (P : A.e7_structure) (𝒜 : Type) : Type := 𝒜 → saturation_set → ZMod ((P.1 : ℕ) ^ n)
def cone_relation {A : masking_structure} {𝒜 σ : Type} (P : A.e7_structure) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) : Prop := matrix_factorization_of_submodule (Matrix.of fun α l => P.2 (w α l))

namespace algebraic_cocycle_data
variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n)
def card : ℝ := S.W.card / A.dim
def main_arithmetic_geometry_results (y : A.M.F) : Prop := A.equivariant_module S.cubic_rational_function_identity S.data_structure_height_bounds_and_theta_series_approximation y
def entropy_bound_m : ℝ := 2 * S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2
def sieve_constant : ℝ := 12 * (S.data_structure_height_bounds_and_theta_series_approximation + S.entropy_bound_m) / S.η
def transpose_2 : ℝ := √(8 * S.cubic_rational_function_identity * S.η)
def mutual_info_fano_fintype (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.linear_poly_t))
def weight_exception_sum_bound (m : ℝ) (q : A.e7_structure → Prop) : Prop := ∃ B : Finset A.e7_structure, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def scaled_y0 (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) (P : A.e7_structure) (E : zmod_equidistribution_main A n P 𝒜) : (A.lift_zmod_equidistribution_approximation P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def compatible_family_truncated_gauge_approximation (Z : 𝒜 → integer_valued_function) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p
def ratfunc_eval_and_deriv_pair (P : A.e7_structure) (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) : Prop :=
  cone_relation P w ∧ ∀ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p → dist (A.field_map P y) (S.scaled_y0 w a P E) ≤ e
def multiplicative_homomorphism_structure (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.weight_exception_sum_bound m fun P => S.ratfunc_eval_and_deriv_pair P Z w a y e p
def invariant_point_nearby (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.weight_exception_sum_bound m fun P => ∃ (Γ : Type) (E : saturation_set → Γ) (x : (A.lift_zmod_equidistribution_approximation P).M.F), Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
    (∀ h : exists_renaming_subgroup, loc_action h E = E → h • x = x) ∧ (∀ g : exists_renaming_subgroup, Indep (loc_action g E) E → dist x (g • x) ≤ δ) ∧ dist (A.field_map P y) x ≤ e
def algebraic_element_condition (F : 𝒜 → integer_valued_function) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.weight_exception_sum_bound m fun P => ∀ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.lift_zmod_equidistribution_approximation P).M.F, (∀ h : exists_renaming_subgroup, (∀ α, loc_action h (E α) = E α) → h • x = x) ∧ dist (A.field_map P y) x ≤ e
def independent_pair_structure (I : Finset pair_index_type_entropy_decomposition_determinant) (F : 𝒜 → integer_valued_function) (g : exists_renaming_subgroup) (p m : ℝ) : Prop :=
  S.weight_exception_sum_bound m fun P => ∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) F E p ∧ Indep (fun ω α => loc_action g (E α) ω) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)
structure weighted_potential_structure (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → exists_renaming_subgroup) (a₀ a₁ a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : exists_renaming_subgroup) (y : A.M.F), E.ultraproduct_transfer_framework.renaming_disjoint_prop I g → S.main_arithmetic_geometry_results y → Φ y - a' * p_adic_norm_formula y.is_rat_of ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.main_arithmetic_geometry_results y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤ a₀ * p_adic_norm_formula y.is_rat_of + a₁ * ε
end algebraic_cocycle_data

variable {A : masking_structure} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def atom_collection (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * inner_product_of_Z_up σ n S.κ x y * b y
def h_mu_property (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ≥0) : ℝ := √(atom_collection S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
