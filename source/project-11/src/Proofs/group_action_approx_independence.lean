import Proofs.siegel_lattice_approximation

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.group_action_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ}

def has_disjoint_complement (I : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup) : Prop := ∃ K : Finset pair_index_type_entropy_decomposition_determinant, Disjoint I K ∧ Renaming g.1 K

def approx_indep_condition (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (e m : ℝ) : Prop :=
  S.def_finite_exception_set m fun P => ∃ (Γ : Type) (E : product_finite_type → Γ) (w : (A.res P).M.F), Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
    (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • w = w) ∧ dist (A.res_functorial_map P y) w ≤ e

def uniform_approx_condition (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → integer_field_index) (y :
    A.M.F)
    (e p m : ℝ) : Prop :=
  S.def_finite_exception_set m fun P => ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ n), approximation_by_modular_encoding ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : exists_renaming_subgroup, (∀ α, loc_rename h (E α) = E α) → h • w = w) ∧ dist (A.res_functorial_map P y) w ≤ e

def existence_good_family (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset pair_index_type_entropy_decomposition_determinant)
    (F : σ → integer_field_index) (g : exists_renaming_subgroup) (p m : ℝ) : Prop :=
  S.def_finite_exception_set m fun P => ∃ E : σ → product_finite_type → ZMod ((P : ℕ) ^ n), approximation_by_modular_encoding ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => loc_rename g⁻¹ (E α) ω) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)

structure sieve_data_sieve_main_bounds (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.is_meet_generated y → S.is_meet_generated z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : exists_renaming_subgroup) (y : A.M.F), has_disjoint_complement I g → S.is_meet_generated y → Φ y - a' * norm_from_origin y.shift_by_neg_mean ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.is_meet_generated y → Φ y ≤ a * norm_from_origin y.shift_by_neg_mean

def indep_twist_prop : Prop :=
  ∀ {Γ : Type} (E : product_finite_type → Γ) (I K K' : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) → probabilistic_independence_bounds.related_by_perm_on_finset g K K' →
      Indep E (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) →
    Indep (loc_rename g E) E ∧ Indep (probabilistic_independence_bounds.shifted_pair (loc_rename g E) E) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)

def dist_invariance_prop : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction exists_renaming_subgroup X] [IsIsometricSMul exists_renaming_subgroup X] {Γ : Type} (E : product_finite_type → Γ)
    (w : X) (g g' : exists_renaming_subgroup), (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • w = w) → Indep (loc_rename g E) E →
    Indep (loc_rename g' E) E → dist w (g • w) = dist w (g' • w)

def displacement_existence_prop : Prop :=
  ∀ {A : adelic_structure} (y : A.M.F), A.finite_step_range_condition y → ∀ N : Finset pair_index_type_entropy_decomposition_determinant, ∃ (g : exists_renaming_subgroup)
    (N' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint N N' ∧ dist y (g • y) ^ 2 = 2 * norm_from_origin y.shift_by_neg_mean ^ 2 ∧
    ∀ {Γ : Type} (E : product_finite_type → Γ), DependsOn E (N : Set pair_index_type_entropy_decomposition_determinant) → DependsOn (loc_rename g E) (N' : Set pair_index_type_entropy_decomposition_determinant)

def step_improvement_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (e m : ℝ),
    S.is_meet_generated y → approx_indep_condition S I y e m → 0 ≤ e → m + 2 * S.alpha_real_definition < S.prime_count_in_range.card →
    ∃ g : exists_renaming_subgroup, has_disjoint_complement I g ∧ norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean ≤ Real.sqrt 2 * norm_from_origin y.shift_by_neg_mean + (4 * e +
        S.beta_real_definition) ∧
      approx_indep_condition S I (y ⊞₂ g • y) (2 * e + S.beta_real_definition) (m + S.alpha_real_definition)

def iterative_bound_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) (a a'
      μ : ℝ),
    sieve_data_sieve_main_bounds S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.alpha_real_definition → ∀ (j : ℕ) (y : A.M.F) (ρ :
        ℕ)
      (D e m : ℝ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.sum_abs_finset →
      2 ^ j * (D + 2 * S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2) ≤ S.eval_with_offset → approx_indep_condition S I y
          e m → 0 ≤ e →
      m + 2 * j * S.alpha_real_definition < S.prime_count_in_range.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * norm_from_origin y.shift_by_neg_mean + 4 * j * (a + 2 * a') * (e +
          S.beta_real_definition) + μ

def approx_monotone_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (e m e' m'
      : ℝ),
    approx_indep_condition S I y e m → e ≤ e' → m ≤ m' → approx_indep_condition S I y e' m'

def extend_independence_prop : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → integer_field_index) (I I' : Finset
      pair_index_type_entropy_decomposition_determinant)
    (E₀ : σ → product_finite_type → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set pair_index_type_entropy_decomposition_determinant)) → Disjoint I I' →
    approximation_by_modular_encoding q V E₀ p →
      ∃ E : σ → product_finite_type → ZMod q, approximation_by_modular_encoding q V E p ∧ Indep (fun ω α => E α ω) (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I)

def twist_to_approx_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (I : Finset pair_index_type_entropy_decomposition_determinant) (F : σ → integer_field_index) (g : exists_renaming_subgroup) (y : A.M.F) (e p m m' : ℝ), uniform_approx_condition S F y e p m
        →
    existence_good_family S I F g p m' → approx_indep_condition S I (g⁻¹ • y) e (m + m')

def surjective_lift_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    {τ : Type} [Fintype τ] [DecidableEq τ] (F : σ → integer_field_index) (Z : τ → integer_field_index) (w :
        lattice_approximation.compatible_family_lattice_approximation A n τ) (y : A.M.F)
      (e p m m' : ℝ) (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    lattice_approximation.bounded_approximation_property_step_approximation_galois S Z w y e p m → lattice_approximation.galois_action_compat S w → S.def_finite_exception_set m'
        (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    uniform_approx_condition S F y e p (m + m')

def additivity_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → integer_field_index) (y y' : A.M.F) (e e' p m m' : ℝ), uniform_approx_condition S F y e p m → uniform_approx_condition S F y' e' p
        m' →
    S.is_meet_generated y → S.is_meet_generated y' → uniform_approx_condition S F (y ⊞₂ y') (e + e' + S.beta_real_definition) p (m + m' +
        S.alpha_real_definition)

def scaling_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → integer_field_index) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0), uniform_approx_condition S F y e p m →
    uniform_approx_condition S F (ξ • y) (ξ * e) p m

def perturbation_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → integer_field_index) (y y' : A.M.F) (e e' p m : ℝ), uniform_approx_condition S F y e p m → dist y' y ≤ e' →
    uniform_approx_condition S F y' (e + e') p m

def monotone_in_e_antitone_p_m : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → integer_field_index) (y : A.M.F) (e p m e' p' m' : ℝ), uniform_approx_condition S F y e p m → e ≤ e' → p' ≤ p → m
        ≤ m' →
    uniform_approx_condition S F y e' p' m'

def invariant_under_lipschitz_composition : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → integer_field_index) (y : A.M.F) (e p m : ℝ) (φ : ℝ → ℝ) (hφ : entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ), LipschitzWith 1
        φ →
    uniform_approx_condition S F y e p m → uniform_approx_condition S F (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.comp φ hφ y) e p m

def all_axioms_conjunction_group_action_approximation : Prop :=
  indep_twist_prop ∧ dist_invariance_prop ∧ displacement_existence_prop ∧ step_improvement_prop ∧ iterative_bound_prop ∧ approx_monotone_prop ∧
    extend_independence_prop ∧ twist_to_approx_prop ∧ surjective_lift_prop ∧ additivity_prop ∧ scaling_prop ∧ perturbation_prop ∧
    monotone_in_e_antitone_p_m ∧ invariant_under_lipschitz_composition

end multivariate_polynomial_homogeneous.group_action_approximation
