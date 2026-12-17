import Proofs.sieve_bilinear_lift_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds (prod_mk_2 coordinate_projection_probabilistic_independence_bounds)
open bounded_height_framework.E (integer_valued_function good_polynomial_condition_approximation_framework)

def is_fixed_by_group_element (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup) : Prop := loc_rename g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀

namespace algebraic_cocycle_data
variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
def approximation_property_sieve_approximation_properties_2 (I₀ I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∃ (Γ : Type) (E : product_finite_type → Γ) (x : (A.residue_map_abbrev P).M.F), Indep E (coordinate_projection_probabilistic_independence_bounds I) ∧
    (∀ h : exists_renaming_subgroup, is_fixed_by_group_element I₀ h → loc_rename h E = E → h • x = x) ∧
    (∀ g : exists_renaming_subgroup, is_fixed_by_group_element I₀ g → Indep (loc_rename g E) (prod_mk_2 E (coordinate_projection_probabilistic_independence_bounds I₀)) → dist x (g • x) ≤ δ) ∧ dist (A.fiber_map_x P y) x ≤ e
def equivariance_property_sieve_approximation_properties (I₀ I : Finset pair_index_type_entropy_decomposition_determinant) (F : 𝒜 → integer_valued_function) (g : exists_renaming_subgroup) (p m : ℝ) : Prop :=
  S.almost_every_def m fun P => ∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) F E p ∧ ∃ (Γ : Type) (V : product_finite_type → Γ), Indep V (coordinate_projection_probabilistic_independence_bounds I) ∧
    ∀ h : exists_renaming_subgroup, is_fixed_by_group_element I₀ h → loc_rename h V = V → ∀ α, loc_rename h (loc_rename g (E α)) = loc_rename g (E α)
end algebraic_cocycle_data

def bilinear_extension_sum {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) : σ ⊕ σ → 𝒮 ⊕ 𝒜 ⊕ 𝒜 → R
  | .inl α => Sum.elim (w α ∘ .inl) (Sum.elim (w α ∘ .inr) 0)
  | .inr α => Sum.elim (w α ∘ .inl) (Sum.elim 0 (w α ∘ .inr))

def group_independence_transfer_sieve_bilinear_intersection_axioms_3 : Prop := ∀ {Γ : Type} (E : product_finite_type → Γ) (I K K' : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup), Disjoint I (K ∪ K') → Disjoint K' K →
  DependsOn E ((I ∪ K : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) → probabilistic_independence_bounds.related_by_perm_on_finset g K K' → Indep E (coordinate_projection_probabilistic_independence_bounds I) →
  is_fixed_by_group_element I g ∧ Indep (loc_rename g E) (coordinate_projection_probabilistic_independence_bounds (I ∪ K))
def modular_independence_extension_sieve_bilinear_intersection_axioms_3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → integer_valued_function) (I I' : Finset pair_index_type_entropy_decomposition_determinant)
  (E₀ : σ → product_finite_type → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set pair_index_type_entropy_decomposition_determinant)) → Disjoint I I' → good_polynomial_condition_approximation_framework q V E₀ p →
  ∃ (E : σ → product_finite_type → ZMod q) (J : Finset pair_index_type_entropy_decomposition_determinant), good_polynomial_condition_approximation_framework q V E p ∧ Disjoint I J ∧ ∀ α, DependsOn (E α) (J : Set pair_index_type_entropy_decomposition_determinant)
def combined_approximation_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → integer_valued_function)
  (I₀ I : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup) (y : A.M.F) (e p m m' : ℝ), S.algebraic_element_condition F y e p m → S.equivariance_property_sieve_approximation_properties I₀ I F g p m' →
  S.approximation_property_sieve_approximation_properties_2 I₀ I (g • y) (2 * (norm_from_origin y.shift_by_neg_mean + e)) e (m + m')
def distance_bound_under_group_action_sieve_bilinear_intersection_axioms : Prop := ∀ {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ : Type} (E : product_finite_type → Γ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (x : W.M.F)
  (δ : ℝ), Indep E (coordinate_projection_probabilistic_independence_bounds I₀) → (∀ h : exists_renaming_subgroup, is_fixed_by_group_element I₀ h → loc_rename h E = E → h • x = x) →
  (∀ g : exists_renaming_subgroup, is_fixed_by_group_element I₀ g → Indep (loc_rename g E) (prod_mk_2 E (coordinate_projection_probabilistic_independence_bounds I₀)) → dist x (g • x) ≤ δ) →
  (∀ h : exists_renaming_subgroup, is_fixed_by_group_element I₀ h → dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : exists_renaming_subgroup, is_fixed_by_group_element I₀ g → is_fixed_by_group_element I₀ g' →
    Indep (loc_rename g E) (prod_mk_2 E (coordinate_projection_probabilistic_independence_bounds I₀)) → Indep (loc_rename g' (prod_mk_2 (loc_rename g E) E)) (prod_mk_2 (prod_mk_2 (loc_rename g E) E) (coordinate_projection_probabilistic_independence_bounds I₀)) →
    dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def iterative_approximation_step_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (I₀ I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (δ e m : ℝ), I₀ ⊆ I →
  S.main_arithmetic_geometry_results y → S.approximation_property_sieve_approximation_properties_2 I₀ I y δ e m →
  (∃ g : exists_renaming_subgroup, E.ultraproduct_transfer_framework.renaming_disjoint_prop I g ∧ S.approximation_property_sieve_approximation_properties_2 I₀ I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.sqrt_eight_lambda_eta) (m + S.sieve_constant)) ∧
  (m + S.sieve_constant < S.card → ∀ h : exists_renaming_subgroup, is_fixed_by_group_element I₀ h → dist y (h • y) ≤ 2 * δ + 2 * e + S.sqrt_eight_lambda_eta)
def potential_function_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (I₀ I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) {j₀ : ℕ}
  (h : Fin j₀ → exists_renaming_subgroup) (a₀ a₁ a' μ : ℝ), I₀ ⊆ I → (∀ l, is_fixed_by_group_element I₀ (h l)) → S.power_condition I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' →
  0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.equivariant_module ρ D y → 2 ^ j * ρ ≤ S.quadratic_fourier_condition → 2 ^ j * (D + S.entropy_bound_m) ≤ S.hensel_lift_main →
  S.approximation_property_sieve_approximation_properties_2 I₀ I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.sieve_constant < S.card →
  Φ y ≤ (a₀ + j * a') * norm_from_origin y.shift_by_neg_mean + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.sqrt_eight_lambda_eta)) + μ

def main_implies_combined_bound : Prop := is_sieve → combined_approximation_bound_sieve_bilinear_intersection_axioms
def group_independence_implies_distance_bound : Prop := group_independence_transfer_sieve_bilinear_intersection_axioms_3 → distance_bound_under_group_action_sieve_bilinear_intersection_axioms
def full_chain_to_iterative_approximation : Prop := is_sieve → transcendence_height_bounds → group_independence_transfer_sieve_bilinear_intersection_axioms_3 → distance_bound_under_group_action_sieve_bilinear_intersection_axioms → iterative_approximation_step_sieve_bilinear_intersection_axioms
def transcendence_and_approximation_to_potential_bound : Prop := transcendence_height_bounds → iterative_approximation_step_sieve_bilinear_intersection_axioms → potential_function_bound

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
