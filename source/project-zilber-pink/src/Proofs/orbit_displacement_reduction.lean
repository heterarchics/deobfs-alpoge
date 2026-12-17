import Proofs.independent_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultraproduct_transfer_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m

def independence_transfer_property : Prop :=
  ∀ {Γ : Type} (E : saturation_set → Γ) (I K K' : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) → probabilistic_independence_bounds.related_by_perm_on_finset g K K' → Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) →
    Indep (loc_action g E) E ∧ Indep (probabilistic_independence_bounds.pair_height_add (loc_action g E) E) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)

def isometric_orbit_distance_equality_axioms_hypotheses_approximation_properties_2 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction exists_renaming_subgroup X] [IsIsometricSMul exists_renaming_subgroup X] {Γ : Type} (E : saturation_set → Γ) (w : X) (g g' : exists_renaming_subgroup),
    (∀ h : exists_renaming_subgroup, loc_action h E = E → h • w = w) → Indep (loc_action g E) E → Indep (loc_action g' E) E → dist w (g • w) = dist w (g' • w)

def orbit_displacement_existence_axioms_hypotheses_approximation_properties_2 : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (y : A.M.F), A.finite_step_range_condition y → ∀ N : Finset pair_index_type_entropy_decomposition_determinant, ∃ (g : exists_renaming_subgroup) (N' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * p_adic_norm_formula y.is_rat_of ^ 2 ∧
    ∀ {Γ : Type} (E : saturation_set → Γ), DependsOn E (N : Set pair_index_type_entropy_decomposition_determinant) → DependsOn (loc_action g E) (N' : Set pair_index_type_entropy_decomposition_determinant)

def symmetry_extension_2 : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (e m : ℝ),
    S.main_arithmetic_geometry_results y → invariant_point_nearby S I y e m → 0 ≤ e → m + 2 * S.sieve_constant < S.W.card →
    ∃ g : exists_renaming_subgroup, renaming_disjoint_prop I g ∧ p_adic_norm_formula (y ⊞₂ g • y).is_rat_of ≤ Real.sqrt 2 * p_adic_norm_formula y.is_rat_of + (4 * e + S.transpose_2) ∧
      invariant_point_nearby S I (y ⊞₂ g • y) (2 * e + S.transpose_2) (m + S.sieve_constant)

def iterative_bound : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    weighted_potential_structure S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.sieve_constant →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.cubic_rational_function_identity →
      2 ^ j * (D + 2 * S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2) ≤ S.data_structure_height_bounds_and_theta_series_approximation → invariant_point_nearby S I y e m → 0 ≤ e → m + 2 * j * S.sieve_constant < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * p_adic_norm_formula y.is_rat_of + 4 * j * (a + 2 * a') * (e + S.transpose_2) + μ

def parameter_monotonicity : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (e m e' m' : ℝ),
    invariant_point_nearby S I y e m → e ≤ e' → m ≤ m' → invariant_point_nearby S I y e' m'

def independent_extension_over_finite_field_axioms_hypotheses_approximation_properties : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → integer_valued_function) (I I' : Finset pair_index_type_entropy_decomposition_determinant) (E₀ : σ → saturation_set → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set pair_index_type_entropy_decomposition_determinant)) → Disjoint I I' → good_polynomial_condition_approximation_framework q V E₀ p →
    ∃ E : σ → saturation_set → ZMod q, good_polynomial_condition_approximation_framework q V E p ∧ Indep (fun ω α => E α ω) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)

def inverse_action_parameter_compatibility_axioms_hypotheses_approximation_properties : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset pair_index_type_entropy_decomposition_determinant) (F : σ → integer_valued_function)
    (g : exists_renaming_subgroup) (y : A.M.F) (e p m m' : ℝ), algebraic_element_condition S F y e p m → independent_pair_structure S I F g p m' → invariant_point_nearby S I (g⁻¹ • y) e (m + m')

def additive_approximation_property : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → integer_valued_function) (Z : τ → integer_valued_function) (w : modular_family_condition A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    approximation_bound_condition_sieve_approximation_implications S Z w y e p m → cone_group_action_compat S w →
    S.weight_exception_sum_bound m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    algebraic_element_condition S F y e p (m + m')

def subadditivity_approximation_property : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y y' : A.M.F)
    (e e' p m m' : ℝ), algebraic_element_condition S F y e p m → algebraic_element_condition S F y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    algebraic_element_condition S F (y ⊞₂ y') (e + e' + S.transpose_2) p (m + m' + S.sieve_constant)

def scalar_mul_approximation_property : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), algebraic_element_condition S F y e p m → algebraic_element_condition S F (ξ • y) (ξ * e) p m

def perturbation_approximation_property_axioms_hypotheses_approximation_properties : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y y' : A.M.F)
    (e e' p m : ℝ), algebraic_element_condition S F y e p m → dist y' y ≤ e' → algebraic_element_condition S F y' (e + e') p m

def monotonicity_approximation_property_axioms_hypotheses_approximation_properties : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y : A.M.F)
    (e p m e' p' m' : ℝ), algebraic_element_condition S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → algebraic_element_condition S F y e' p' m'

def lipschitz_composition_approximation_property : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_valued_function) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ), LipschitzWith 1 φ →
    algebraic_element_condition S F y e p m → algebraic_element_condition S F (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.comp φ hφ y) e p m

def all_approximation_properties_conjunction_axioms_hypotheses_approximation_properties : Prop :=
  independence_transfer_property ∧ isometric_orbit_distance_equality_axioms_hypotheses_approximation_properties_2 ∧ orbit_displacement_existence_axioms_hypotheses_approximation_properties_2 ∧ symmetry_extension_2 ∧ iterative_bound ∧ parameter_monotonicity ∧
  independent_extension_over_finite_field_axioms_hypotheses_approximation_properties ∧ inverse_action_parameter_compatibility_axioms_hypotheses_approximation_properties ∧ additive_approximation_property ∧ subadditivity_approximation_property ∧ scalar_mul_approximation_property ∧ perturbation_approximation_property_axioms_hypotheses_approximation_properties ∧ monotonicity_approximation_property_axioms_hypotheses_approximation_properties ∧ lipschitz_composition_approximation_property

end bounded_height_framework.E.ultraproduct_transfer_framework
