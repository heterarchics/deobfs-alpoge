import Proofs.flow_update_sieve_parameters

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block seminorm_structure)

def parameter_bounds_statement : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), main_hypothesis_bundle_derivation_property_equivalence S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def conclusion_first_component : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), main_hypothesis_bundle_derivation_property_equivalence S b C J t Q → (extended_object S b J t Q).parameter_constraints_scaled_element_existence
def conclusion_second_component : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), main_hypothesis_bundle_derivation_property_equivalence S b C J t Q → (extended_object S b J t Q).approximation_with_degree_bound
def conclusion_third_component : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), main_hypothesis_bundle_derivation_property_equivalence S b C J t Q → (extended_object S b J t Q).step_forward_construction
def conclusion_fourth_component : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), main_hypothesis_bundle_derivation_property_equivalence S b C J t Q → (extended_object S b J t Q).step_backward_construction

structure good_kernel_structure_sieve_bilinear_intersection_axioms {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) : Prop where
  low : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 60 → K.S.main_arithmetic_geometry_results y
  mid : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 10 → K.approx_condition_D y
  main_implication_11 : ∀ y, K.approx_condition_D y → K.S.main_arithmetic_geometry_results y
  mono : ∀ c c' y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ c' → K.good_sequence_condition_witness_weighted_valuation c' y
  mv : ∀ (g : exists_renaming_subgroup) y, A.finite_step_range_condition y → d.D (g • y) = d.D y ∧ p_adic_norm_formula (g • y).is_rat_of = p_adic_norm_formula y.is_rat_of ∧ (∀ c, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c (g • y)) ∧
    (K.cubic_dominated_by_u_approximate_embedding_pairing y → K.cubic_dominated_by_u_approximate_embedding_pairing (g • y)) ∧ (K.approx_condition_D y → K.approx_condition_D (g • y))
  box : ∀ c c' y y', K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c' y' → c + c' ≤ K.Q ^ 60 → K.good_sequence_condition_witness_weighted_valuation (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation (N * c) ((N : ℝ≥0) • y)
  card_fin_m_fintype : ∀ y, A.finite_step_range_condition y → K.cubic_dominated_by_u_approximate_embedding_pairing y → K.good_sequence_condition_witness_weighted_valuation 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.good_sequence_condition_witness_weighted_valuation c y → A.sub_module_closure_inductive (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.sub_module_closure_inductive T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.good_sequence_condition_witness_weighted_valuation 1 x →
    K.approx_condition_D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) ∧ K.approx_condition_D (x ⊞₂ (N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T)
  zero : K.good_sequence_condition_witness_weighted_valuation 0 0
def all_kernels_are_good : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → good_kernel_structure_sieve_bilinear_intersection_axioms K

structure good_carry_structure {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → integer_valued_function) a y e e' i i' c c', K.lie_algebra_data Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.lie_algebra_data Z a y e' i' c'
  mv : ∀ (Z : σ → integer_valued_function) a y e i c (g : exists_renaming_subgroup), (∀ α, Loc (Z α)) → K.lie_algebra_data Z a y e i c → K.lie_algebra_data (transformed_process g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → integer_valued_function) a y e i c, bounded_prime_predicate Z Z' K.π → K.lie_algebra_data Z a y e (i + 1) c → K.lie_algebra_data Z' a y e i c
  box : ∀ (Z : σ → integer_valued_function) a b y y' e e' i c c', K.lie_algebra_data Z a y e i c → K.lie_algebra_data Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.lie_algebra_data Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → integer_valued_function) a y e i c (N : ℕ), K.lie_algebra_data Z a y e i c → K.lie_algebra_data Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  card_fin_m_fintype : ∀ (Z : σ → integer_valued_function) a y e i, K.cubic_dominated_by_u_approximate_embedding_pairing y → K.lie_algebra_data Z a y e i 1 → K.lie_algebra_data Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → integer_valued_function) i, K.lie_algebra_data Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.lie_algebra_data (Z ∘ f) b y e i c → K.lie_algebra_data Z a y e i c
  scaled_level_bound_from_approximation : ∀ (Z : σ → integer_valued_function) a y e i c, K.lie_algebra_data Z a y e i c → ultraproduct_transfer_framework.algebraic_element_condition K.S Z y e (i * K.π) (c * K.μ)
def all_carry_structures_hold : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], good_carry_structure K σ

def existence_of_approximation_with_transfer : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → integer_valued_function) (z : σ → ℝ) (g : exists_renaming_subgroup),
  realizes_L Z z 0 → (∀ α, K.growth_rate_param ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  compatible_family_truncated_gauge_approximation K.S Z K.π 0 ∧ compatible_family_truncated_gauge_approximation K.S Z (10 * K.π) 0 ∧ (bounded_prime_predicate (transformed_process g Z) Z' K.π → compatible_family_truncated_gauge_approximation K.S Z' (10 * K.π) 0)
def approximation_distance_and_norm_bounds : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), compatible_family_truncated_gauge_approximation K.S Z (10 * K.π) 0 → K.lie_algebra_data Z a y e i c → K.lie_algebra_data Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - h_mu_property K.S a b| ≤ e + e' + 1 ∧
  |fin_sum_inclusion y.is_rat_of y'.is_rat_of - atom_collection K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * h_mu_property K.S b 0 + e' * (h_mu_property K.S a 0 + 2 * e) + 1 ∧
  |p_adic_norm_formula y.is_rat_of - h_mu_property K.S a 0| ≤ e ∧ |y.step_mean| ≤ e ∧ h_mu_property K.S a a = 0

def existence_of_transfer_map_for_top_bot : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → integer_valued_function) (z : σ → ℝ), good_element_structure_valuation_integral_closure_convergence top bot → Fintype.card B ≤ K.Q → realizes_L Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.growth_rate_param) ≤ Real.exp (z (top β))) →
  ∃ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple (flow_update top bot c) Z) (K.π / 4)
def approximation_invariance_under_transform : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), good_element_structure_valuation_integral_closure_convergence top bot →
  (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) →
  (K.lie_algebra_data (primrec_fst_of_tuple (flow_update top bot c) Z) a y e i m ↔ K.lie_algebra_data Z a y e i m)
def weight_substitution_preserves_approximation_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : seminorm_structure dep → integer_valued_function)
  (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.partition_block.b_matrix_equality_from_gamma β) = 0) →
  (K.lie_algebra_data (G.apply_group_element_at_index dep z F) (ξ • G.wt dep s t) y e i m ↔ K.lie_algebra_data F (ξ • G.wt dep s t) y e i m)
def approximation_relation_basic_properties : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (pt : A.X q), (∀ α, Loc (Z α)) →
  projector_pair_structure Z pt id 0 0 ∧ (∀ φ p δ p' δ', projector_pair_structure Z pt φ p δ → p ≤ p' → δ ≤ δ' → projector_pair_structure Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', projector_pair_structure Z pt φ p δ → projector_pair_structure Z pt φ' p' δ' → projector_pair_structure Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (nonvanishing_specialization_derivation_wronskian_galois_invariance : A.X q), projector_pair_structure Z pt φ p δ → projector_pair_structure Z nonvanishing_specialization_derivation_wronskian_galois_invariance φ p (δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invariance)
def separation_implies_approximation_existence : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.separation_data Z z α γ a y → K.S.weight_exception_sum_bound K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.growth_rate_param ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → projector_pair_structure (A := A) (q := q) Z ((A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59)

def height_bound_with_logarithmic_terms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.triangle_and_distance_bounds C → 1 ≤ R → k ≤ R → A.finite_step_range_condition x → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x R → A.sub_module_closure_inductive T → (A.pl q).atom_2 Λ = 0 →
  (A.pl q).atom_2 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (p_adic_norm_formula x.is_rat_of + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * fin_sum_inclusion x.is_rat_of x.is_rat_of - δ * J * p_adic_norm_formula x.is_rat_of ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -dual_weighted_def d q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) ≤ X → dual_weighted_def d q Λ x ≤ Y →
  k * epsilon_lift d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of + (k : ℝ) ^ 2 / 2 + δ * (2 * p_adic_norm_formula x.is_rat_of + k))
def bilinear_form_bound_with_group_action : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (J c S_maps_basis_into_U eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : exists_renaming_subgroup)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive K → (A.pl q).atom_2 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → epsilon_lift d q p T ≤ J * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of + S_maps_basis_into_U) →
  (∀ T, epsilon_lift d q Λ T + J * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of x.is_rat_of - eL ≤ epsilon_lift d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  prime_excluded_weighted_sum_group_action_invariance A q S K ≤ J * c * valued_lattice.rel S K - epsilon_lift d q (g • Λ) S - epsilon_lift d q Λ K + 4 + 2 * S_maps_basis_into_U + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end bounded_height_framework.E.sieve_parameter_context
