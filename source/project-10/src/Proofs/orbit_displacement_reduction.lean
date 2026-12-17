import Proofs.independent_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultraproduct_transfer_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation

def independence_transfer_property : Prop :=
  ∀ {Γ : Type} (E : product_finite_type → Γ) (I K K' : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) → probabilistic_independence_bounds.related_by_perm_on_finset g K K' → Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) →
    Indep (loc_rename g E) E ∧ Indep (probabilistic_independence_bounds.shifted_pair (loc_rename g E) E) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)

def isometric_orbit_distance_equality_axioms_hypotheses_approximation_properties_2 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction exists_renaming_subgroup X] [IsIsometricSMul exists_renaming_subgroup X] {Γ : Type} (E : product_finite_type → Γ) (w : X) (g g' : exists_renaming_subgroup),
    (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • w = w) → Indep (loc_rename g E) E → Indep (loc_rename g' E) E → dist w (g • w) = dist w (g' • w)

def orbit_displacement_existence_axioms_hypotheses_approximation_properties_2 : Prop :=
  ∀ {A : adelic_structure} (y : A.M.F), A.finite_step_range_condition y → ∀ N : Finset pair_index_type_entropy_decomposition_determinant, ∃ (g : exists_renaming_subgroup) (N' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * norm_from_origin y.shift_by_neg_mean ^ 2 ∧
    ∀ {Γ : Type} (E : product_finite_type → Γ), DependsOn E (N : Set pair_index_type_entropy_decomposition_determinant) → DependsOn (loc_rename g E) (N' : Set pair_index_type_entropy_decomposition_determinant)

def iterative_displacement_reduction : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (e m : ℝ),
    S.main_arithmetic_geometry_results y → bounded_by_product_decomp S I y e m → 0 ≤ e → m + 2 * S.sieve_constant < S.W.card →
    ∃ g : exists_renaming_subgroup, renaming_disjoint_prop I g ∧ norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean ≤ Real.sqrt 2 * norm_from_origin y.shift_by_neg_mean + (4 * e + S.alg_ev_map) ∧
      bounded_by_product_decomp S I (y ⊞₂ g • y) (2 * e + S.alg_ev_map) (m + S.sieve_constant)

def sup_norm_shift_bounds : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    weighted_potential_structure S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.sieve_constant →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.quadratic_fourier_condition →
      2 ^ j * (D + 2 * S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2) ≤ S.hensel_lift_main → bounded_by_product_decomp S I y e m → 0 ≤ e → m + 2 * j * S.sieve_constant < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * norm_from_origin y.shift_by_neg_mean + 4 * j * (a + 2 * a') * (e + S.alg_ev_map) + μ

def parameter_monotonicity : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (e m e' m' : ℝ),
    bounded_by_product_decomp S I y e m → e ≤ e' → m ≤ m' → bounded_by_product_decomp S I y e' m'

def independent_extension_over_finite_field_axioms_hypotheses_approximation_properties : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → integer_valued_function) (I I' : Finset pair_index_type_entropy_decomposition_determinant) (E₀ : σ → product_finite_type → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set pair_index_type_entropy_decomposition_determinant)) → Disjoint I I' → good_polynomial_condition_approximation_framework q V E₀ p →
    ∃ E : σ → product_finite_type → ZMod q, good_polynomial_condition_approximation_framework q V E p ∧ Indep (fun ω α => E α ω) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)

def inverse_action_parameter_compatibility_axioms_hypotheses_approximation_properties : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset pair_index_type_entropy_decomposition_determinant) (F : σ → integer_valued_function)
    (g : exists_renaming_subgroup) (y : A.M.F) (e p m m' : ℝ), uniform_independent_approximation S F y e p m → independent_pair_structure S I F g p m' → bounded_by_product_decomp S I (g⁻¹ • y) e (m + m')

def additive_approximation_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → integer_valued_function) (Z : τ → integer_valued_function) (w : modular_family_condition A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    approximation_bound_condition_sieve_approximation_implications S Z w y e p m → equivariant_submodule_morphism S w →
    S.almost_every_def m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    uniform_independent_approximation S F y e p (m + m')

def subadditivity_approximation_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y y' : A.M.F)
    (e e' p m m' : ℝ), uniform_independent_approximation S F y e p m → uniform_independent_approximation S F y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    uniform_independent_approximation S F (y ⊞₂ y') (e + e' + S.alg_ev_map) p (m + m' + S.sieve_constant)

def scalar_mul_approximation_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), uniform_independent_approximation S F y e p m → uniform_independent_approximation S F (ξ • y) (ξ * e) p m

def perturbation_approximation_property_axioms_hypotheses_approximation_properties : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y y' : A.M.F)
    (e e' p m : ℝ), uniform_independent_approximation S F y e p m → dist y' y ≤ e' → uniform_independent_approximation S F y' (e + e') p m

def monotonicity_approximation_property_axioms_hypotheses_approximation_properties : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y : A.M.F)
    (e p m e' p' m' : ℝ), uniform_independent_approximation S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → uniform_independent_approximation S F y e' p' m'

def lipschitz_composition_approximation_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ), LipschitzWith 1 φ →
    uniform_independent_approximation S F y e p m → uniform_independent_approximation S F (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.comp φ hφ y) e p m

def all_approximation_properties_conjunction_axioms_hypotheses_approximation_properties : Prop :=
  independence_transfer_property ∧ isometric_orbit_distance_equality_axioms_hypotheses_approximation_properties_2 ∧ orbit_displacement_existence_axioms_hypotheses_approximation_properties_2 ∧ iterative_displacement_reduction ∧ sup_norm_shift_bounds ∧ parameter_monotonicity ∧
  independent_extension_over_finite_field_axioms_hypotheses_approximation_properties ∧ inverse_action_parameter_compatibility_axioms_hypotheses_approximation_properties ∧ additive_approximation_property ∧ subadditivity_approximation_property ∧ scalar_mul_approximation_property ∧ perturbation_approximation_property_axioms_hypotheses_approximation_properties ∧ monotonicity_approximation_property_axioms_hypotheses_approximation_properties ∧ lipschitz_composition_approximation_property

end bounded_height_framework.E.ultraproduct_transfer_framework
