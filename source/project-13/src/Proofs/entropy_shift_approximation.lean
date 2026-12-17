import Proofs.sieve_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.homogeneous_eval_membership_relation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

def entropy_shift_condition : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
    realizes_L Z z π → good_tuple_structure_truncated_gauge_approximation S Z (π + ∑ α, 2 * Real.exp (n * S.linear_poly_t - z α)) 0

def swap_update_condition : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    good_tuple_structure_truncated_gauge_approximation S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → good_tuple_structure_truncated_gauge_approximation S (elementary_row_equiv Z α γ β χ) p (m + 2 * T)

def matrix_combination_condition : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → integer_valued_function) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    good_tuple_structure_truncated_gauge_approximation S Z p m → S.almost_every_def m' (fun P => Function.Surjective
                                                       (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    good_tuple_structure_truncated_gauge_approximation S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

def transcendence_height_bounds : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (y y' : A.M.F), S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    S.almost_every_def S.sieve_constant fun P => A.Sub_scaled P y y' ≤ S.η ∧
      dist (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') ≤ S.sqrt_eight_lambda_eta ∧
      dist y y' ≤ dist (A.fiber_map_x P y) (A.fiber_map_x P y') + S.sqrt_eight_lambda_eta ∧
      inner_product_form (A.fiber_map_x P y) (A.fiber_map_x P y') ≤ inner_product_form y y' + S.sqrt_eight_lambda_eta ^ 2 / 2

def zeta_distance_bounds : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      integer_valued_function) (P : Nat.Primes) (E E' : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E p → good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.entropy_bound_expression (p + p')

def zeta_metric_identity_condition_sieve_approximation_implications : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → uniform_random_variable (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = weighted_distance S a b ∧ norm_from_origin (S.ζ P E a) = weighted_distance S a 0 ∧
      inner_product_form (S.ζ P E a) (S.ζ P E b) = atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

def metric_cauchy_schwarz_condition : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    weighted_distance S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

def single_coordinate_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → field_structure_field_extension_transfer (Z α) (z α) π → S.threshold_value + π + p ≤ 1 / 2 →
    ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (⌈(ξ : ℝ) * S.threshold_natural⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.false_paired_element_from_galois) ∧
      ∀ P ∈ S.W, ∀ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E p →
        dist (A.fiber_map_x P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.entropy_bound_expression (S.threshold_value + π + p)) + 2

def implication_chain_primary_results : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ field_structure_field_extension_transfer (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.threshold_natural⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.quadratic_fourier_condition → S.threshold_value + π + p ≤ 1 / 2 →
    ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ weighted_sum_bound_sieve_approximation_implications S z a ∧
      multiplicative_homomorphism_structure S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.entropy_bound_expression (S.threshold_value + π + p)) + Fintype.card (σ × Fin n) *
          (2 + S.sqrt_eight_lambda_eta)) p
        (2 * weighted_sum_bound_sieve_approximation_implications S z a / S.η)

def zeta_measurable_implication : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), equivariant_submodule_morphism S (fun P E => S.ζ P E a) ∧ equivariant_submodule_morphism S fun P E => S.ζ' P E a

def approximation_monotone_in_parameters_sieve_approximation_implications : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m → e ≤
          e' → p' ≤ p → m ≤ m' → approximation_bound_condition_sieve_approximation_implications S Z w y e' p' m'

def approximation_preserved_under_projection : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m →
          approximation_bound_condition_sieve_approximation_implications S Z (fun P E => (w P E).shift_by_neg_mean) y.shift_by_neg_mean e p m

def approximation_implies_distance_bound : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m → equivariant_submodule_morphism S w →
          (∀ α, Loc (Z α)) →
    S.almost_every_def m fun P => ∀ (g : exists_renaming_subgroup) E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (transformed_process g Z) E p →
        dist (A.fiber_map_x P (g • y)) (w P E) ≤ e

def approximation_equivariant_under_group : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ) (g : exists_renaming_subgroup), approximation_bound_condition_sieve_approximation_implications S Z w y e p m →
          equivariant_submodule_morphism S w → (∀ α, Loc (Z α)) → approximation_bound_condition_sieve_approximation_implications S (transformed_process g Z) w (g • y) e p m

def approximation_under_configuration_change : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → integer_valued_function) (π : ℝ),
          approximation_bound_condition_sieve_approximation_implications S Z w y e p m → twisted_all_steps_in_complement Z Z' π → approximation_bound_condition_sieve_approximation_implications S Z' w y e (p - π) m

def approximation_under_target_perturbation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
          approximation_bound_condition_sieve_approximation_implications S Z w y e p m → dist y' y ≤ e' → approximation_bound_condition_sieve_approximation_implications S Z w y' (e + e') p m

def approximation_under_weight_perturbation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ) (w' : prime_modulus_property A n σ) (e' : ℝ), approximation_bound_condition_sieve_approximation_implications S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, uniform_random_variable (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        approximation_bound_condition_sieve_approximation_implications S Z w' y (e + e') p m

def approximation_transfer_via_surjection : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → integer_valued_function) (Y : τ → integer_valued_function) (v : prime_modulus_property A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    approximation_bound_condition_sieve_approximation_implications S Y v y e p m →
    S.almost_every_def m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    approximation_bound_condition_sieve_approximation_implications S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

def approximation_additive_combination : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ) (w' : prime_modulus_property A n σ) (y' : A.M.F) (e' m' : ℝ),
    approximation_bound_condition_sieve_approximation_implications S Z w y e p m → approximation_bound_condition_sieve_approximation_implications S Z w' y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    approximation_bound_condition_sieve_approximation_implications S Z (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.sqrt_eight_lambda_eta) p (m + m' + S.sieve_constant)

def approximation_pigeonhole_distance : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ) (w' : prime_modulus_property A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    approximation_bound_condition_sieve_approximation_implications S Z w y e p m → approximation_bound_condition_sieve_approximation_implications S Z w' y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' → good_tuple_structure_truncated_gauge_approximation S Z p m'' →
    m + m' + m'' + S.sieve_constant < S.W.card →
    ∃ P ∈ S.W, ∃ E, uniform_random_variable (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.sqrt_eight_lambda_eta

def weighted_approximation_projection_invariance : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z a y.shift_by_neg_mean e p m

def weighted_approximation_embedding_extension : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    multiplicative_homomorphism_structure S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) →
        multiplicative_homomorphism_structure S Z a y e p m

def weighted_approximation_linear_combination_swap : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, tag_of (fun j => a (α, j)) l ≤ tag_of (fun j => a (γ, j)) l) →
    (multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S (elementary_row_equiv Z α γ β χ) a y e p (m + 2 * T)) ∧
      (multiplicative_homomorphism_structure S (elementary_row_equiv Z α γ β χ) a y e p m → multiplicative_homomorphism_structure S Z a y e p (m + 2 * T))

def weighted_approximation_scalar_multiplication : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    multiplicative_homomorphism_structure S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

def weighted_approximation_additive_combination : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z b y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    multiplicative_homomorphism_structure S Z (a + b) (y ⊞₂ y') (e + e' + S.sqrt_eight_lambda_eta) p (m + m' + S.sieve_constant)

def scaling_invariance_of_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z (ξ • a) (ξ • y) (ξ * e) p m

def triangle_inequality_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z b y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' → good_tuple_structure_truncated_gauge_approximation S Z p m'' →
    m + m' + m'' + S.sieve_constant < S.W.card →
    |dist y y' - weighted_distance S a b| ≤ e + e' + S.sqrt_eight_lambda_eta ∧
      |inner_product_form y y' - atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
                          e * weighted_distance S b 0 + e' * norm_from_origin y + S.sqrt_eight_lambda_eta ^ 2 / 2

def lipschitz_approximation_invariance : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (w : prime_modulus_property A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (polynomial_expression_quadratic_form_packing_bounds : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (polynomial_expression_quadratic_form_packing_bounds P)) → (∀ P ∈ S.W, ∀ x, A.fiber_map_x P (f x) = polynomial_expression_quadratic_form_packing_bounds P (A.fiber_map_x P x)) →
    approximation_bound_condition_sieve_approximation_implications S Z w y e p m → approximation_bound_condition_sieve_approximation_implications S Z (fun P E => polynomial_expression_quadratic_form_packing_bounds P (w P E)) (f y) e p m

def projected_triangle_inequality : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → multiplicative_homomorphism_structure S Z b y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' → good_tuple_structure_truncated_gauge_approximation S Z p m'' →
    m + m' + m'' + S.sieve_constant < S.W.card →
    |inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean - atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
                        e * weighted_distance S b 0 + e' * norm_from_origin y + S.sqrt_eight_lambda_eta ^ 2 / 2 + e * e'

def single_approximation_bounds : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → good_tuple_structure_truncated_gauge_approximation S Z p m'' → m + m'' < S.W.card →
    |norm_from_origin y - weighted_distance S a 0| ≤ e ∧ |norm_from_origin y.shift_by_neg_mean - weighted_distance S a 0| ≤ e ∧ |y.step_mean| ≤ e

def approximation_via_zeta : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    multiplicative_homomorphism_structure S Z a y e p m → approximation_bound_condition_sieve_approximation_implications S Z (fun P E => S.ζ' P E a) y (e + S.teichmuller_lift_zero_teichmuller_lift_aggregation * ∑ x, (a x : ℝ)) p m

def unit_scalar_preserves_smoothness_and_degree : Prop :=
  ∀ {A : adelic_structure} (d : entropy_structure A) (y : A.M.F) (R : ℕ) (g : exists_renaming_subgroup), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
    A.finite_step_range_condition (g • y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) R ∧ d.D (g • y) = d.D y

def integer_scalar_preserves_smoothness_and_bounds_degree_sieve_approximation_implications : Prop :=
  ∀ {A : adelic_structure} (d : entropy_structure A) (y : A.M.F) (R k : ℕ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
    A.finite_step_range_condition ((k : ℝ≥0) • y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

def all_approximation_properties_conjunction_sieve_approximation_implications : Prop :=
  entropy_shift_condition ∧ swap_update_condition ∧ matrix_combination_condition ∧ transcendence_height_bounds ∧ zeta_distance_bounds ∧ zeta_metric_identity_condition_sieve_approximation_implications ∧ metric_cauchy_schwarz_condition ∧ single_coordinate_approximation ∧ implication_chain_primary_results ∧ zeta_measurable_implication ∧
  approximation_monotone_in_parameters_sieve_approximation_implications ∧ approximation_preserved_under_projection ∧ approximation_implies_distance_bound ∧ approximation_equivariant_under_group ∧ approximation_under_configuration_change ∧ approximation_under_target_perturbation ∧ approximation_under_weight_perturbation ∧ approximation_transfer_via_surjection ∧ approximation_additive_combination ∧
      approximation_pigeonhole_distance ∧
  weighted_approximation_projection_invariance ∧ weighted_approximation_embedding_extension ∧ weighted_approximation_linear_combination_swap ∧ weighted_approximation_scalar_multiplication ∧ weighted_approximation_additive_combination ∧ scaling_invariance_of_approximation ∧ triangle_inequality_approximation ∧ single_approximation_bounds ∧ approximation_via_zeta ∧
      lipschitz_approximation_invariance ∧ projected_triangle_inequality ∧ unit_scalar_preserves_smoothness_and_degree ∧ integer_scalar_preserves_smoothness_and_bounds_degree_sieve_approximation_implications

def existence_of_mollification_parameter : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
    large_params_struct S b J t → growth_param_conditions n b C S.c₀ J t → realizes_L Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    good_tuple_structure_truncated_gauge_approximation S Z (π + J⁻¹) 0

def main_approximation_existence_sieve_approximation_implications : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    large_params_struct S b J t → growth_param_conditions n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ field_structure_field_extension_transfer (Z α) (z α) π) → π ≤
                        J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊t ^ (b + 16)⌋₊ ∧ S.main_arithmetic_geometry_results y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, top_val n S.κ (fun j => a (α, j)) * z α +
          (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      multiplicative_homomorphism_structure S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

def combined_approximation_property_sieve_approximation_implications : Prop := existence_of_mollification_parameter ∧ main_approximation_existence_sieve_approximation_implications

end bounded_height_framework.E.homogeneous_eval_membership_relation
