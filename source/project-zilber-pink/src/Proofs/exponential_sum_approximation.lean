import Proofs.sieve_approximation_defs

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.structure_lt_m
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

def exponential_sum_bound_property : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
    realizes_L Z z π → compatible_family_truncated_gauge_approximation S Z (π + ∑ α, 2 * Real.exp (n * S.linear_poly_t - z α)) 0

def site_transformation_bound_property : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    compatible_family_truncated_gauge_approximation S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → compatible_family_truncated_gauge_approximation S (unit_from_truncation Z α γ β χ) p (m + 2 * T)

def matrix_composition_additivity : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → integer_valued_function) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    compatible_family_truncated_gauge_approximation S Z p m → S.weight_exception_sum_bound m' (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    compatible_family_truncated_gauge_approximation S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

def transcendence_height_bounds : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (y y' : A.M.F), S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    S.weight_exception_sum_bound S.sieve_constant fun P => A.vec_single_of_vanishing P y y' ≤ S.η ∧
      dist (A.field_map P (y ⊞₂ y')) (A.field_map P y ⊞₂ A.field_map P y') ≤ S.transpose_2 ∧
      dist y y' ≤ dist (A.field_map P y) (A.field_map P y') + S.transpose_2 ∧
      fin_sum_inclusion (A.field_map P y) (A.field_map P y') ≤ fin_sum_inclusion y y' + S.transpose_2 ^ 2 / 2

def zeta_distance_bounds : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (P : Nat.Primes) (E E' : σ → saturation_set → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E p → good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.mutual_info_fano_fintype (p + p')

def zeta_distance_formula : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → proper_analytic_action_data (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = h_mu_property S a b ∧ p_adic_norm_formula (S.ζ P E a) = h_mu_property S a 0 ∧
      fin_sum_inclusion (S.ζ P E a) (S.ζ P E b) = atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

def zeta_distance_upper_bound : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
    h_mu_property S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

def single_coordinate_approximation : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → has_bound_predicate (Z α) (z α) π → S.threshold_value + π + p ≤ 1 / 2 →
    ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (⌈(ξ : ℝ) * S.threshold_natural⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.false_paired_element_from_galois) ∧
      ∀ P ∈ S.W, ∀ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E p →
        dist (A.field_map P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.mutual_info_fano_fintype (S.threshold_value + π + p)) + 2

def implication_chain_primary_results : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ has_bound_predicate (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.threshold_natural⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.cubic_rational_function_identity → S.threshold_value + π + p ≤ 1 / 2 →
    ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ weighted_sum_bound_sieve_approximation_implications S z a ∧
      multiplicative_homomorphism_structure S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.mutual_info_fano_fintype (S.threshold_value + π + p)) + Fintype.card (σ × Fin n) * (2 + S.transpose_2)) p
        (2 * weighted_sum_bound_sieve_approximation_implications S z a / S.η)

def zeta_measurable : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin n → ℝ≥0), cone_group_action_compat S (fun P E => S.ζ P E a) ∧ cone_group_action_compat S fun P E => S.ζ' P E a

def approximation_monotone_increasing : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → approximation_bound_condition_sieve_approximation_implications S Z w y e' p' m'

def approximation_projection : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m → approximation_bound_condition_sieve_approximation_implications S Z (fun P E => (w P E).is_rat_of) y.is_rat_of e p m

def approximation_group_action : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m → cone_group_action_compat S w → (∀ α, Loc (Z α)) →
    S.weight_exception_sum_bound m fun P => ∀ (g : exists_renaming_subgroup) E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (transformed_process g Z) E p → dist (A.field_map P (g • y)) (w P E) ≤ e

def group_action_approximation_implications : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ) (g : exists_renaming_subgroup), approximation_bound_condition_sieve_approximation_implications S Z w y e p m → cone_group_action_compat S w → (∀ α, Loc (Z α)) → approximation_bound_condition_sieve_approximation_implications S (transformed_process g Z) w (g • y) e p m

def approximation_size_perturbation : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → integer_valued_function) (π : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m → bounded_prime_predicate Z Z' π → approximation_bound_condition_sieve_approximation_implications S Z' w y e (p - π) m

def approximation_point_perturbation : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m → dist y' y ≤ e' → approximation_bound_condition_sieve_approximation_implications S Z w y' (e + e') p m

def approximation_weight_perturbation : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ) (w' : modular_family_condition A n σ) (e' : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, proper_analytic_action_data (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') → approximation_bound_condition_sieve_approximation_implications S Z w' y (e + e') p m

def approximation_surjectivity_implication : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → integer_valued_function) (Y : τ → integer_valued_function) (v : modular_family_condition A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    approximation_bound_condition_sieve_approximation_implications S Y v y e p m →
    S.weight_exception_sum_bound m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    approximation_bound_condition_sieve_approximation_implications S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

def additivity_close_pair_transcendence : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ) (w' : modular_family_condition A n σ) (y' : A.M.F) (e' m' : ℝ),
    approximation_bound_condition_sieve_approximation_implications S Z w y e p m → approximation_bound_condition_sieve_approximation_implications S Z w' y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    approximation_bound_condition_sieve_approximation_implications S Z (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.transpose_2) p (m + m' + S.sieve_constant)

def existence_of_close_pair_under : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ) (w' : modular_family_condition A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    approximation_bound_condition_sieve_approximation_implications S Z w y e p m → approximation_bound_condition_sieve_approximation_implications S Z w' y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' → compatible_family_truncated_gauge_approximation S Z p m'' →
    m + m' + m'' + S.sieve_constant < S.W.card →
    ∃ P ∈ S.W, ∃ E, proper_analytic_action_data (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.transpose_2

def invariant_under_negation_sieve_approximation_implications : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z a y.is_rat_of e p m

def restriction_to_embedding : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    multiplicative_homomorphism_structure S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) → multiplicative_homomorphism_structure S Z a y e p m

def swap_cost_bound : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → (∀ l, tag_of (fun j => a (α, j)) l ≤ tag_of (fun j => a (γ, j)) l) →
    (multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S (unit_from_truncation Z α γ β χ) a y e p (m + 2 * T)) ∧
      (multiplicative_homomorphism_structure S (unit_from_truncation Z α γ β χ) a y e p m → multiplicative_homomorphism_structure S Z a y e p (m + 2 * T))

def scaling_Z_by_product : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    multiplicative_homomorphism_structure S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

def additivity_of_under_sum_sieve_approximation_implications_3 : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z b y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    multiplicative_homomorphism_structure S Z (a + b) (y ⊞₂ y') (e + e' + S.transpose_2) p (m + m' + S.sieve_constant)

def nonneg_scalar_invariance : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z (ξ • a) (ξ • y) (ξ * e) p m

def distance_and_bilinear_bound_for : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z b y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' → compatible_family_truncated_gauge_approximation S Z p m'' →
    m + m' + m'' + S.sieve_constant < S.W.card →
    |dist y y' - h_mu_property S a b| ≤ e + e' + S.transpose_2 ∧
      |fin_sum_inclusion y y' - atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * h_mu_property S b 0 + e' * p_adic_norm_formula y + S.transpose_2 ^ 2 / 2

def invariant_under_lipschitz_map : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (w : modular_family_condition A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F) (polynomial_expression_quadratic_form_packing_bounds : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (polynomial_expression_quadratic_form_packing_bounds P)) → (∀ P ∈ S.W, ∀ x, A.field_map P (f x) = polynomial_expression_quadratic_form_packing_bounds P (A.field_map P x)) →
    approximation_bound_condition_sieve_approximation_implications S Z w y e p m → approximation_bound_condition_sieve_approximation_implications S Z (fun P E => polynomial_expression_quadratic_form_packing_bounds P (w P E)) (f y) e p m

def bilinear_bound_for_negated : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z b y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' → compatible_family_truncated_gauge_approximation S Z p m'' →
    m + m' + m'' + S.sieve_constant < S.W.card →
    |fin_sum_inclusion y.is_rat_of y'.is_rat_of - atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * h_mu_property S b 0 + e' * p_adic_norm_formula y + S.transpose_2 ^ 2 / 2 + e * e'

def single_config_norm_and_component_bounds : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → compatible_family_truncated_gauge_approximation S Z p m'' → m + m'' < S.W.card →
    |p_adic_norm_formula y - h_mu_property S a 0| ≤ e ∧ |p_adic_norm_formula y.is_rat_of - h_mu_property S a 0| ≤ e ∧ |y.step_mean| ≤ e

def implies_via_zeta : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → approximation_bound_condition_sieve_approximation_implications S Z (fun P E => S.ζ' P E a) y (e + S.teichmuller_lift_zero_teichmuller_lift_aggregation * ∑ x, (a x : ℝ)) p m

def unit_scalar_preserves_smoothness_and_degree : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (y : A.M.F) (R : ℕ) (g : exists_renaming_subgroup), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
    A.finite_step_range_condition (g • y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) R ∧ d.D (g • y) = d.D y

def integer_scalar_preserves_smoothness_and_bounds_degree_sieve_approximation_implications : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (y : A.M.F) (R k : ℕ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
    A.finite_step_range_condition ((k : ℝ≥0) • y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

def master_conjunction_of_all_properties_sieve_approximation_implications : Prop :=
  exponential_sum_bound_property ∧ site_transformation_bound_property ∧ matrix_composition_additivity ∧ transcendence_height_bounds ∧ zeta_distance_bounds ∧ zeta_distance_formula ∧ zeta_distance_upper_bound ∧ single_coordinate_approximation ∧ implication_chain_primary_results ∧ zeta_measurable ∧
  approximation_monotone_increasing ∧ approximation_projection ∧ approximation_group_action ∧ group_action_approximation_implications ∧ approximation_size_perturbation ∧ approximation_point_perturbation ∧ approximation_weight_perturbation ∧ approximation_surjectivity_implication ∧ additivity_close_pair_transcendence ∧ existence_of_close_pair_under ∧
  invariant_under_negation_sieve_approximation_implications ∧ restriction_to_embedding ∧ swap_cost_bound ∧ scaling_Z_by_product ∧ additivity_of_under_sum_sieve_approximation_implications_3 ∧ nonneg_scalar_invariance ∧ distance_and_bilinear_bound_for ∧ single_config_norm_and_component_bounds ∧ implies_via_zeta ∧ invariant_under_lipschitz_map ∧ bilinear_bound_for_negated ∧ unit_scalar_preserves_smoothness_and_degree ∧ integer_scalar_preserves_smoothness_and_bounds_degree_sieve_approximation_implications

def existence_of_approximate_solution_sieve_approximation_implications : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (b C : ℕ) (J t : ℝ) (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
    automorphic_data_axioms S b J t → growth_param_conditions n b C S.c₀ J t → realizes_L Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    compatible_family_truncated_gauge_approximation S Z (π + J⁻¹) 0

def existence_of_good_approximate_solution : Prop :=
  ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (b C : ℕ) (J t : ℝ) (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    automorphic_data_axioms S b J t → growth_param_conditions n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ has_bound_predicate (Z α) (z α) π) → π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊t ^ (b + 16)⌋₊ ∧ S.main_arithmetic_geometry_results y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, lift_sum_formula n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      multiplicative_homomorphism_structure S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

def combined_approximation_property_sieve_approximation_implications : Prop := existence_of_approximate_solution_sieve_approximation_implications ∧ existence_of_good_approximate_solution

end bounded_height_framework.E.structure_lt_m
