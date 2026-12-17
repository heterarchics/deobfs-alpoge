import Proofs.sieve_bilinear_descent

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)
open bounded_height_framework.G (partition_block is_norm_on_R2)

structure kernel_properties_structure {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) : Prop where
  low : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 200 → K.S.main_arithmetic_geometry_results y
  mid : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 10 → K.approx_condition_D y
  main_implication : ∀ y, K.approx_condition_D y → K.S.main_arithmetic_geometry_results y
  mono : ∀ c c' y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ c' → K.good_sequence_condition_witness_weighted_valuation c' y
  mv : ∀ (g : exists_renaming_subgroup) y, A.finite_step_range_condition y → A.D (g • y) = A.D y ∧ norm_from_origin (g • y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean ∧
      (∀ c, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c (g • y)) ∧
    (K.cubic_dominated y → K.cubic_dominated (g • y)) ∧ (K.approx_condition_D y → K.approx_condition_D (g • y))
  box : ∀ c c' y y', K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c' y' → c + c' ≤ K.Q ^ 60 → K.good_sequence_condition_witness_weighted_valuation (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation (N * c) ((N : ℝ≥0) • y)
  card_is_finite : ∀ y, K.cubic_dominated y → K.good_sequence_condition_witness_weighted_valuation 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.good_sequence_condition_witness_weighted_valuation c y → A.sub_module_closure_inductive (y.step l) ∧ -A.degree_2 (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.sub_module_closure_inductive T → -A.degree_2 T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.good_sequence_condition_witness_weighted_valuation 1 x →
    K.approx_condition_D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ∧ K.approx_condition_D (x ⊞₂ (N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T)
  zero : K.good_sequence_condition_witness_weighted_valuation 0 0
def all_kernels_are_good : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure → kernel_properties_structure K

structure witt_relation_structure {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) : Prop where
  mono : ∀ a y e e' i i' c c', K.circuit_decomposition_def Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.circuit_decomposition_def Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → integer_valued_function) φ (w' : σ → 𝒜' → A.computable_with_exp_bound)
      (g : exists_renaming_subgroup) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice φ Z') (i' * K.π) → compatible_weight_pair φ w w' →
        K.circuit_decomposition_def Z w a y e (i + i') c →
    K.circuit_decomposition_def Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.computable_with_exp_bound) (g : exists_renaming_subgroup) a y e i c, (∀ α, Loc (Z α)) →
      twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice φ Z) K.π →
    (∀ v, ψ (φ v) = v) → compatible_weight_pair ψ w w' → K.circuit_decomposition_def Z w a y e (i + 1) c → K.circuit_decomposition_def Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.circuit_decomposition_def Z w a y e i c → K.circuit_decomposition_def Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.circuit_decomposition_def Z w (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.circuit_decomposition_def Z w a y e i c →
      K.circuit_decomposition_def Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  card_is_finite : ∀ a y e i, K.cubic_dominated y → K.circuit_decomposition_def Z w a y e i 1 →
      K.circuit_decomposition_def Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, polynomial_vanishes_on_weight_matrix P w) → K.circuit_decomposition_def Z w 0 0 0 i 0
  shear_map : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) y e i m,
      separates_points_by_algebra_maps top bot →
    (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) →
    (K.circuit_decomposition_def Z (extend_weight_by_correction top bot c w) a y e i m ↔ K.circuit_decomposition_def Z w a y e i m)
  scaled_level_bound_from_approximation : ∀ a y e i c, K.circuit_decomposition_def Z w a y e i c → K.S.symmetric_fixed_point_exists Z y e (i * K.π) (c * K.μ)
def witt_relation_holds_for_all : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound), witt_relation_structure K Z w
structure frame_structure_main_estimates_and_descent {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) (σ : Type) [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] :
    Prop where
  frame : ∀ P, polynomial_vanishes_on_weight_matrix P (K.prodLift_x σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [has_int_sieve_bilinear_intersection_axioms_3 τ] (f : τ → σ), Function.Injective f →
    (∀ β, has_int_sieve_bilinear_intersection_axioms_3.int (f β) = has_int_sieve_bilinear_intersection_axioms_3.int β) →
        compatible_weight_pair (fun v => v ∘ Prod.map f id) (K.prodLift_x τ) (K.prodLift_x σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → has_int_sieve_bilinear_intersection_axioms_3.int α = has_int_sieve_bilinear_intersection_axioms_3.int γ →
    compatible_weight_pair (compose_phi_with_projection (update_add_multiple_main_estimates_and_descent α γ u)) (K.prodLift_x σ)
        (extend_weight_by_correction (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.computable_with_exp_bound)) (K.prodLift_x σ))
  shear_map : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), separates_points_by_algebra_maps top bot →
    (∀ v, add_boundary_correction top bot (-c) (add_boundary_correction top bot c v) = v) ∧ surjective_pair_condition (add_boundary_correction top bot c) ∧
    ((∀ β, has_int_sieve_bilinear_intersection_axioms_3.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_3.int (bot β) = true) → ∀ e : B → A.computable_with_exp_bound,
      compatible_weight_pair (add_boundary_correction top bot c) (extend_weight_by_correction top bot e (K.prodLift_x σ))
          (extend_weight_by_correction top bot (fun β => e β + K.val (c β)) (K.prodLift_x σ)))
def scaled_phase_map_valuation_shift : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n),
    (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ], frame_structure_main_estimates_and_descent K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), module_element_from_integers K dep 0 =
      K.prodLift_x (is_norm_on_R2 dep) ∧
    lift_z_with_pair K dep 0 = id ∧ (∀ v, lift_z_with_pair K dep (-z) (lift_z_with_pair K dep z v) = v) ∧
                     compatible_weight_pair (lift_z_with_pair K dep z) (module_element_from_integers K dep z') (module_element_from_integers K dep (z' + z)) ∧
    (∀ P, polynomial_vanishes_on_weight_matrix P (module_element_from_integers K dep z)) ∧ module_element_from_integers K dep z =
      extend_weight_by_correction (fun β : partition_block dep => ((β, false) : is_norm_on_R2 dep)) (fun β => (β, true))
          (fun β => K.val (z (G.partition_block.fst_2 β))) (K.prodLift_x (is_norm_on_R2 dep))
def pullback_homogeneity_preservation : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure → ∀ {σ : Type} [Fintype σ]
    [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] {τ : Type} [Fintype τ] [DecidableEq τ] [has_int_sieve_bilinear_intersection_axioms_3 τ] (f : τ → σ)
  (Z : σ × K.C → integer_valued_function) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ),
      (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, has_int_sieve_bilinear_intersection_axioms_3.int (f β) = has_int_sieve_bilinear_intersection_axioms_3.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.circuit_decomposition_def (Z ∘ Prod.map f id) (K.prodLift_x τ) b y e i c →
      K.circuit_decomposition_def Z (K.prodLift_x σ) a y e i c
def weight_substitution_preserves_approximation_main_estimates_and_descent : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : is_norm_on_R2 dep × K.C → integer_valued_function)
  (z z' : ι → K.C → ℤ) (s t : partition_block dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.partition_block.fst_2 β) = z' (G.partition_block.fst_2 β)) →
  K.circuit_decomposition_def F (module_element_from_integers K dep z) (ξ • G.wt dep s t) y e i m → K.circuit_decomposition_def F (module_element_from_integers K dep z') (ξ • G.wt dep s t) y e i m
def exponential_pi_parameter_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure →
    (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ) (i : ℕ), realizes_L Z z 0 →
    (∀ α, K.growth_rate_param ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.good_tuple_structure_truncated_gauge_approximation Z (i * K.π) ∧
        K.S.good_tuple_structure_truncated_gauge_approximation Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → integer_valued_function) (z : σ → ℝ), realizes_L Z (K.shifted_value z) 0 →
      Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.growth_rate_param ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.good_tuple_structure_truncated_gauge_approximation Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → |(u : ℝ)| * Real.exp (z γ + K.growth_rate_param) ≤ Real.exp (z α) →
      ∃ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice (compose_phi_with_projection (update_add_multiple_main_estimates_and_descent α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), separates_points_by_algebra_maps top bot →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + 2 * K.x * K.r + K.growth_rate_param) ≤ Real.exp (z (top β))) →
      ∃ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice (add_boundary_correction top bot c) Z) (K.π / 4)
def approximation_stability_and_error_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → integer_valued_function)
  (w : σ → 𝒜 → A.computable_with_exp_bound) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ),
      K.S.good_tuple_structure_truncated_gauge_approximation Z ((10 : ℕ) * K.π) →
  K.circuit_decomposition_def Z w a y e i c → K.circuit_decomposition_def Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤
      K.Q ^ 59 → |dist y y' - weighted_distance K.S a b| ≤ e + e' + 1 ∧
  |inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean - atom_collection K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
                      e * weighted_distance K.S b 0 + e' * (weighted_distance K.S a 0 + 2 * e) + 1 ∧
  |norm_from_origin y.shift_by_neg_mean - weighted_distance K.S a 0| ≤ e ∧ |y.step_mean| ≤ e ∧ weighted_distance K.S a a = 0
def approximation_relation_algebraic_properties : Prop := ∀ {X : Type} [MetricSpace X] [MulAction exists_renaming_subgroup X] [IsIsometricSMul exists_renaming_subgroup X] {σ : Type}
    [Fintype σ] (Z : σ → integer_valued_function)
  (pt : X), (∀ α, Loc (Z α)) → inductive_step_bounded_approximation_arrays Z pt id 0 0 ∧
      (∀ φ p δ p' δ', inductive_step_bounded_approximation_arrays Z pt φ p δ → p ≤ p' → δ ≤ δ' → inductive_step_bounded_approximation_arrays Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', inductive_step_bounded_approximation_arrays Z pt φ p δ → inductive_step_bounded_approximation_arrays Z pt φ' p' δ' → inductive_step_bounded_approximation_arrays Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (nonvanishing_specialization_derivation_wronskian_galois_invarian : X), inductive_step_bounded_approximation_arrays Z pt φ p δ → inductive_step_bounded_approximation_arrays Z nonvanishing_specialization_derivation_wronskian_galois_invarian φ p (δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian)
def existence_of_approximation_with_degree_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.Std → ∀ {σ : Type} [Fintype σ]
    [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] (Z : σ × K.C → integer_valued_function) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  realizes_L Z (K.shifted_value z) 0 → (∀ α, K.size_parameter_class (has_int_sieve_bilinear_intersection_axioms_3.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x,
      (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.cubic_dominated y ∧ K.circuit_decomposition_def Z (K.prodLift_x σ) a y (K.scaled_lambda 60) 100 1 ∧ A.D y ≤ K.degree_weight_finsupp z a + K.scaled_lambda 60 * K.lam * K.J
def sqrt_product_mu_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → integer_valued_function)
  (w w' : σ → 𝒜 → A.computable_with_exp_bound) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ)
  (g : Fin K.k → exists_renaming_subgroup)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ →
      interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.cubic_dominated y → K.circuit_decomposition_def Z w a y (K.scaled_lambda 60) 100 1 →
      (∀ P, polynomial_vanishes_on_weight_matrix P w') →
  (∀ v, twisted_all_steps_in_complement (transformed_process (g v) Z) (canonical_choice (φ v) Z) K.π ∧
    compatible_weight_pair (φ v) w (extend_weight_by_correction (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.computable_with_exp_bound)) w')) →
  ∃ C : A.step_function_structure_matrix_step_filtration_foundations K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.computable_with_exp_bound,
      log_house s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.circuit_decomposition_def Z (extend_weight_by_correction (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w')
        ((K.k : ℝ≥0) • a) (C.ef s)
      (K.k * (2 * K.scaled_lambda 60)) 99 2
def prime_power_approximation_existence : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] (Z : σ × K.C → integer_valued_function) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), realizes_L Z (K.shifted_value z) 0 → (∀ δ, K.growth_rate_param ≤ z δ) → Fintype.card σ ≤
      K.Q ^ 15 → α ≠ γ →
  has_int_sieve_bilinear_intersection_axioms_3.int α = has_int_sieve_bilinear_intersection_axioms_3.int γ → z γ + 2 * K.growth_rate_param ≤ z α → K.cubic_dominated y →
      K.circuit_decomposition_def Z (K.prodLift_x σ) a y (K.scaled_lambda 60) 100 1 →
  interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.almost_every_def K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.growth_rate_param ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    inductive_step_bounded_approximation_arrays (X := A.X P.1) Z ((A.prime_subgroup P.1).scale_selection ((m : ℝ≥0) • y)) (compose_phi_with_projection (update_add_multiple_main_estimates_and_descent α γ (((P.1 : ℕ) : ℤ) ^ m)))
                                                 (K.π / (K.Q : ℝ) ^ 20)
      (m * K.scaled_lambda 59)
def bilinear_extension_sum_injection_lemmas : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), realizes_L Z z 0 →
      K.circuit_decomposition_def Z w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : exists_renaming_subgroup) (Z' : 𝒜 → integer_valued_function), realizes_L (Sum.elim Z Z') (Sum.elim z z) 0 ∧
    K.circuit_decomposition_def (Sum.elim Z Z') (sum_elim_weight w w) (sum_type_weight a a) (y ⊞₂ h • y) (2 * e + 1) i (2 * c + 1) ∧
    weighted_distance K.S (sum_type_weight a a) 0 = √2 * weighted_distance K.S a 0
def decomposition_data_entropy_decomposition_determinant : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_bounds_structure → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F), realizes_L Z z 0 → (∀ α, K.growth_rate_param ≤ z α) →
      Fintype.card 𝒜 ≤ K.Q ^ 15 * 2 ^ K.r →
  K.circuit_decomposition_def Z w a y (K.scaled_lambda 60) 100 1 → ∃ (U : ℕ → A.M.F) (h : ℕ → exists_renaming_subgroup), U 0 = y ∧
      (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧
    ∀ l ≤ K.j₀, K.good_sequence_condition_witness_weighted_valuation (K.Q ^ 43) (U l) ∧ norm_from_origin (U l).shift_by_neg_mean ≤
        √2 ^ l * weighted_distance K.S a 0 + 2 ^ l * (2 * K.scaled_lambda 60)

def height_inequality_for_lattice_points : Prop := ∀ {A : masking_structure} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), cross_axioms A C → 1 ≤ R → k ≤ R → A.finite_step_range_condition x → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x R →
      A.sub_module_closure_inductive T → (A.prime_subgroup q).atom_2 Λ = 0 →
  (A.prime_subgroup q).atom_2 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (norm_from_origin x.shift_by_neg_mean + δ) →
  Real.log (q : ℕ) * (A.prime_subgroup q).b x Λ + J * inner_product_form x.shift_by_neg_mean x.shift_by_neg_mean - δ * J * norm_from_origin x.shift_by_neg_mean ≤
      Real.log (q : ℕ) * (A.prime_subgroup q).b x p →
  -A.dual_weighted_def q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤ X → A.dual_weighted_def q Λ x ≤ Y →
  k * A.submodule_e q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean + (k : ℝ) ^ 2 / 2 + δ * (2 * norm_from_origin x.shift_by_neg_mean + k))
def bilinear_form_bound_via_lattice_data : Prop := ∀ {A : masking_structure} (C J c nat_equiv_unit_finsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : exists_renaming_subgroup)
  (x x' : A.M.F) (S K : A.M.Sub Unit), cross_axioms A C → A.sub_module_closure_inductive S → A.sub_module_closure_inductive K → (A.prime_subgroup q).atom_2 p =
      0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.submodule_e q p T ≤ J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean + nat_equiv_unit_finsupp) →
  (∀ T, A.submodule_e q Λ T + J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean - eL ≤ A.submodule_e q p T) →
      Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.prime_excluded_weighted_sum_group_action_invariance q S K ≤ J * c * valued_lattice.rel S K - A.submodule_e q
      (g • Λ) S - A.submodule_e q Λ K + 4 + 2 * nat_equiv_unit_finsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
