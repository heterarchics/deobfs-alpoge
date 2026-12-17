import Proofs.sieve_data_descent

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple flow_update good_element_structure_valuation_integral_closure_convergence)
open bounded_height_framework.G (partition_block seminorm_structure)

structure good_kernel_structure_sieve_bilinear_intersection_axioms {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) : Prop where
  low : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 200 → K.S.main_arithmetic_geometry_results y
  mid : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 10 → K.approx_condition_D y
  main_implication_11 : ∀ y, K.approx_condition_D y → K.S.main_arithmetic_geometry_results y
  mono : ∀ c c' y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ c' → K.good_sequence_condition_witness_weighted_valuation c' y
  mv : ∀ (g : exists_renaming_subgroup) y, A.finite_step_range_condition y → A.D (g • y) = A.D y ∧ p_adic_norm_formula (g • y).is_rat_of = p_adic_norm_formula y.is_rat_of ∧ (∀ c, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c (g • y)) ∧
    (K.cubic_dominated_by_u_approximate_embedding_pairing y → K.cubic_dominated_by_u_approximate_embedding_pairing (g • y)) ∧ (K.approx_condition_D y → K.approx_condition_D (g • y))
  box : ∀ c c' y y', K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c' y' → c + c' ≤ K.Q ^ 60 → K.good_sequence_condition_witness_weighted_valuation (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation (N * c) ((N : ℝ≥0) • y)
  card_fin_m_fintype : ∀ y, K.cubic_dominated_by_u_approximate_embedding_pairing y → K.good_sequence_condition_witness_weighted_valuation 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.good_sequence_condition_witness_weighted_valuation c y → A.sub_module_closure_inductive (y.step l) ∧ -A.degree_2 (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.sub_module_closure_inductive T → -A.degree_2 T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.good_sequence_condition_witness_weighted_valuation 1 x →
    K.approx_condition_D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) ∧ K.approx_condition_D (x ⊞₂ (N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T)
  zero : K.good_sequence_condition_witness_weighted_valuation 0 0
def all_kernels_are_good : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → good_kernel_structure_sieve_bilinear_intersection_axioms K

structure good_carry_structure {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) : Prop where
  mono : ∀ a y e e' i i' c c', K.lie_algebra_data Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.lie_algebra_data Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → integer_valued_function) φ (w' : σ → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (g : exists_renaming_subgroup) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple φ Z') (i' * K.π) → compatible_weight_transfer φ w w' → K.lie_algebra_data Z w a y e (i + i') c →
    K.lie_algebra_data Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (g : exists_renaming_subgroup) a y e i c, (∀ α, Loc (Z α)) → bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple φ Z) K.π →
    (∀ v, ψ (φ v) = v) → compatible_weight_transfer ψ w w' → K.lie_algebra_data Z w a y e (i + 1) c → K.lie_algebra_data Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.lie_algebra_data Z w a y e i c → K.lie_algebra_data Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.lie_algebra_data Z w (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.lie_algebra_data Z w a y e i c → K.lie_algebra_data Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  card_fin_m_fintype : ∀ a y e i, K.cubic_dominated_by_u_approximate_embedding_pairing y → K.lie_algebra_data Z w a y e i 1 → K.lie_algebra_data Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, cone_relation P w) → K.lie_algebra_data Z w 0 0 0 i 0
  apply_equiv_x : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) y e i m, good_element_structure_valuation_integral_closure_convergence top bot →
    (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) →
    (K.lie_algebra_data Z (modified_weights top bot c w) a y e i m ↔ K.lie_algebra_data Z w a y e i m)
  scaled_level_bound_from_approximation : ∀ a y e i c, K.lie_algebra_data Z w a y e i c → K.S.algebraic_element_condition Z y e (i * K.π) (c * K.μ)
def all_carry_structures_hold : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2), good_carry_structure K Z w
structure good_frame_structure_sieve_bilinear_intersection_axioms {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) (σ : Type) [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] : Prop where
  frame : ∀ P, cone_relation P (K.row_at_label σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [has_int_sieve_bilinear_intersection_axioms_2 τ] (f : τ → σ), Function.Injective f →
    (∀ β, has_int_sieve_bilinear_intersection_axioms_2.int (f β) = has_int_sieve_bilinear_intersection_axioms_2.int β) → compatible_weight_transfer (fun v => v ∘ Prod.map f id) (K.row_at_label τ) (K.row_at_label σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → has_int_sieve_bilinear_intersection_axioms_2.int α = has_int_sieve_bilinear_intersection_axioms_2.int γ →
    compatible_weight_transfer (reindex_valuation (elementary_row_update α γ u)) (K.row_at_label σ) (modified_weights (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (K.row_at_label σ))
  apply_equiv_x : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), good_element_structure_valuation_integral_closure_convergence top bot →
    (∀ v, reduced_valuation top bot (-c) (reduced_valuation top bot c v) = v) ∧ surjective_pair_condition (reduced_valuation top bot c) ∧
    ((∀ β, has_int_sieve_bilinear_intersection_axioms_2.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_2.int (bot β) = true) → ∀ e : B → A.main_hypotheses_bundle_automorphic_transfer_framework_2,
      compatible_weight_transfer (reduced_valuation top bot c) (modified_weights top bot e (K.row_at_label σ)) (modified_weights top bot (fun β => e β + K.val (c β)) (K.row_at_label σ)))
def all_frame_structures_hold : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ], good_frame_structure_sieve_bilinear_intersection_axioms K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), evaluate_z_on_dep K dep 0 = K.row_at_label (seminorm_structure dep) ∧
    lift_z_with_pair K dep 0 = id ∧ (∀ v, lift_z_with_pair K dep (-z) (lift_z_with_pair K dep z v) = v) ∧ compatible_weight_transfer (lift_z_with_pair K dep z) (evaluate_z_on_dep K dep z') (evaluate_z_on_dep K dep (z' + z)) ∧
    (∀ P, cone_relation P (evaluate_z_on_dep K dep z)) ∧ evaluate_z_on_dep K dep z =
      modified_weights (fun β : partition_block dep => ((β, false) : seminorm_structure dep)) (fun β => (β, true)) (fun β => K.val (z (G.partition_block.b_matrix_equality_from_gamma β))) (K.row_at_label (seminorm_structure dep))
def injective_reindexing_preserves_approximation : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] {τ : Type} [Fintype τ] [DecidableEq τ] [has_int_sieve_bilinear_intersection_axioms_2 τ] (f : τ → σ)
  (Z : σ × K.C → integer_valued_function) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, has_int_sieve_bilinear_intersection_axioms_2.int (f β) = has_int_sieve_bilinear_intersection_axioms_2.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.lie_algebra_data (Z ∘ Prod.map f id) (K.row_at_label τ) b y e i c → K.lie_algebra_data Z (K.row_at_label σ) a y e i c
def weight_substitution_preserves_approximation_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : seminorm_structure dep × K.C → integer_valued_function)
  (z z' : ι → K.C → ℤ) (s t : partition_block dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.partition_block.b_matrix_equality_from_gamma β) = z' (G.partition_block.b_matrix_equality_from_gamma β)) →
  K.lie_algebra_data F (evaluate_z_on_dep K dep z) (ξ • G.wt dep s t) y e i m → K.lie_algebra_data F (evaluate_z_on_dep K dep z') (ξ • G.wt dep s t) y e i m
def main_approximation_existence_statement : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ) (i : ℕ), realizes_L Z z 0 →
    (∀ α, K.growth_rate_param ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.compatible_family_truncated_gauge_approximation Z (i * K.π) ∧ K.S.compatible_family_truncated_gauge_approximation Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → integer_valued_function) (z : σ → ℝ), realizes_L Z (K.shifted_value z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.growth_rate_param ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.compatible_family_truncated_gauge_approximation Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → |(u : ℝ)| * Real.exp (z γ + K.growth_rate_param) ≤ Real.exp (z α) →
      ∃ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple (reindex_valuation (elementary_row_update α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), good_element_structure_valuation_integral_closure_convergence top bot →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + 2 * K.x * K.r + K.growth_rate_param) ≤ Real.exp (z (top β))) →
      ∃ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple (reduced_valuation top bot c) Z) (K.π / 4)
def approximation_distance_and_norm_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → integer_valued_function)
  (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.compatible_family_truncated_gauge_approximation Z ((10 : ℕ) * K.π) →
  K.lie_algebra_data Z w a y e i c → K.lie_algebra_data Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - h_mu_property K.S a b| ≤ e + e' + 1 ∧
  |fin_sum_inclusion y.is_rat_of y'.is_rat_of - atom_collection K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * h_mu_property K.S b 0 + e' * (h_mu_property K.S a 0 + 2 * e) + 1 ∧
  |p_adic_norm_formula y.is_rat_of - h_mu_property K.S a 0| ≤ e ∧ |y.step_mean| ≤ e ∧ h_mu_property K.S a a = 0
def approximation_relation_basic_properties : Prop := ∀ {X : Type} [MetricSpace X] [MulAction exists_renaming_subgroup X] [IsIsometricSMul exists_renaming_subgroup X] {σ : Type} [Fintype σ] (Z : σ → integer_valued_function)
  (pt : X), (∀ α, Loc (Z α)) → projector_pair_structure Z pt id 0 0 ∧ (∀ φ p δ p' δ', projector_pair_structure Z pt φ p δ → p ≤ p' → δ ≤ δ' → projector_pair_structure Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', projector_pair_structure Z pt φ p δ → projector_pair_structure Z pt φ' p' δ' → projector_pair_structure Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (nonvanishing_specialization_derivation_wronskian_galois_invariance : X), projector_pair_structure Z pt φ p δ → projector_pair_structure Z nonvanishing_specialization_derivation_wronskian_galois_invariance φ p (δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invariance)
def approximation_with_degree_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] (Z : σ × K.C → integer_valued_function) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  realizes_L Z (K.shifted_value z) 0 → (∀ α, K.size_bound_class (has_int_sieve_bilinear_intersection_axioms_2.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.cubic_dominated_by_u_approximate_embedding_pairing y ∧ K.lie_algebra_data Z (K.row_at_label σ) a y (K.scaled_lambda 60) 100 1 ∧ A.D y ≤ K.weighted_sum_sieve_parameters_and_approximation z a + K.scaled_lambda 60 * K.lam * K.J
def group_action_extension_of_approximation_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → integer_valued_function)
  (w w' : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → exists_renaming_subgroup)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.cubic_dominated_by_u_approximate_embedding_pairing y → K.lie_algebra_data Z w a y (K.scaled_lambda 60) 100 1 → (∀ P, cone_relation P w') →
  (∀ v, bounded_prime_predicate (transformed_process (g v) Z) (primrec_fst_of_tuple (φ v) Z) K.π ∧
    compatible_weight_transfer (φ v) w (modified_weights (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) w')) →
  ∃ C : A.step_function_structure_matrix_step_filtration_foundations K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.main_hypotheses_bundle_automorphic_transfer_framework_2, log_house s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.lie_algebra_data Z (modified_weights (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.box_sum_over_finite_set s)
      (K.k * (2 * K.scaled_lambda 60)) 99 2
def separation_implies_approximation_existence : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] (Z : σ × K.C → integer_valued_function) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), realizes_L Z (K.shifted_value z) 0 → (∀ δ, K.growth_rate_param ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  has_int_sieve_bilinear_intersection_axioms_2.int α = has_int_sieve_bilinear_intersection_axioms_2.int γ → z γ + 2 * K.growth_rate_param ≤ z α → K.cubic_dominated_by_u_approximate_embedding_pairing y → K.lie_algebra_data Z (K.row_at_label σ) a y (K.scaled_lambda 60) 100 1 →
  interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.weight_exception_sum_bound K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.growth_rate_param ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    projector_pair_structure (X := A.X P.1) Z ((A.filter_add_step P.1).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) (reindex_valuation (elementary_row_update α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.scaled_lambda 59)
def doubling_approximation_via_group_element : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), realizes_L Z z 0 → K.lie_algebra_data Z w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : exists_renaming_subgroup) (Z' : 𝒜 → integer_valued_function), realizes_L (Sum.elim Z Z') (Sum.elim z z) 0 ∧
    K.lie_algebra_data (Sum.elim Z Z') (sum_elim_weight w w) (sum_elim_coeff a a) (y ⊞₂ h • y) (2 * e + 1) i (2 * c + 1) ∧
    h_mu_property K.S (sum_elim_coeff a a) 0 = √2 * h_mu_property K.S a 0
def decomposition_data_entropy_decomposition_determinant : Prop := ∀ {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n), K.parameter_constraints_scaled_element_existence → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) (y : A.M.F), realizes_L Z z 0 → (∀ α, K.growth_rate_param ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 15 * 2 ^ K.r →
  K.lie_algebra_data Z w a y (K.scaled_lambda 60) 100 1 → ∃ (U : ℕ → A.M.F) (h : ℕ → exists_renaming_subgroup), U 0 = y ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧
    ∀ l ≤ K.j₀, K.good_sequence_condition_witness_weighted_valuation (K.Q ^ 43) (U l) ∧ p_adic_norm_formula (U l).is_rat_of ≤ √2 ^ l * h_mu_property K.S a 0 + 2 ^ l * (2 * K.scaled_lambda 60)

def height_bound_with_logarithmic_terms : Prop := ∀ {A : masking_structure} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), height_axioms_sieve_bilinear_intersection_axioms_3 A C → 1 ≤ R → k ≤ R → A.finite_step_range_condition x → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x R → A.sub_module_closure_inductive T → (A.filter_add_step q).atom_2 Λ = 0 →
  (A.filter_add_step q).atom_2 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (p_adic_norm_formula x.is_rat_of + δ) →
  Real.log (q : ℕ) * (A.filter_add_step q).b x Λ + J * fin_sum_inclusion x.is_rat_of x.is_rat_of - δ * J * p_adic_norm_formula x.is_rat_of ≤ Real.log (q : ℕ) * (A.filter_add_step q).b x p →
  -A.dual_weighted_def q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) ≤ X → A.dual_weighted_def q Λ x ≤ Y →
  k * A.epsilon_lift q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of + (k : ℝ) ^ 2 / 2 + δ * (2 * p_adic_norm_formula x.is_rat_of + k))
def bilinear_form_bound_with_group_action : Prop := ∀ {A : masking_structure} (C J c S_maps_basis_into_U eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : exists_renaming_subgroup)
  (x x' : A.M.F) (S K : A.M.Sub Unit), height_axioms_sieve_bilinear_intersection_axioms_3 A C → A.sub_module_closure_inductive S → A.sub_module_closure_inductive K → (A.filter_add_step q).atom_2 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.epsilon_lift q p T ≤ J * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of + S_maps_basis_into_U) →
  (∀ T, A.epsilon_lift q Λ T + J * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of - eL ≤ A.epsilon_lift q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.prime_excluded_weighted_sum_group_action_invariance q S K ≤ J * c * valued_lattice.rel S K - A.epsilon_lift q (g • Λ) S - A.epsilon_lift q Λ K + 4 + 2 * S_maps_basis_into_U + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
