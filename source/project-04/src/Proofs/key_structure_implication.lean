import Proofs.flow_update_sieve_parameters

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

def parameter_constraints_main_implication_chain_2 : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), extended_structure_with_deg_bound S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def conclusion_first_component : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), extended_structure_with_deg_bound S b C J t Q → (default_parameters S b J t Q).parameter_constraints_scaled_element_existence
def conclusion_second_component : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), extended_structure_with_deg_bound S b C J t Q → (default_parameters S b J t Q).main_existence_statement_scaled_element_existence
def conclusion_third_component : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), extended_structure_with_deg_bound S b C J t Q → (default_parameters S b J t Q).step_forward_construction
def conclusion_fourth_component : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), extended_structure_with_deg_bound S b C J t Q → (default_parameters S b J t Q).step_backward_construction

structure key_structure_main_implication_chain_2 {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) : Prop where
  low : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 60 → K.S.main_arithmetic_geometry_results y
  mid : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 10 → K.approx_condition_D y
  main_implication_4 : ∀ y, K.approx_condition_D y → K.S.main_arithmetic_geometry_results y
  mono : ∀ c c' y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ c' → K.good_sequence_condition_witness_weighted_valuation c' y
  mv : ∀ (g : exists_renaming_subgroup) y, A.finite_step_range_condition y → d.D (g • y) = d.D y ∧ norm_from_origin (g • y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean ∧ (∀ c, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c (g • y)) ∧
    (K.cubic_dominated y → K.cubic_dominated (g • y)) ∧ (K.approx_condition_D y → K.approx_condition_D (g • y))
  box : ∀ c c' y y', K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c' y' → c + c' ≤ K.Q ^ 60 → K.good_sequence_condition_witness_weighted_valuation (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation (N * c) ((N : ℝ≥0) • y)
  card_is_finite : ∀ y, A.finite_step_range_condition y → K.cubic_dominated y → K.good_sequence_condition_witness_weighted_valuation 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.good_sequence_condition_witness_weighted_valuation c y → A.sub_module_closure_inductive (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.sub_module_closure_inductive T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.good_sequence_condition_witness_weighted_valuation 1 x →
    K.approx_condition_D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ∧ K.approx_condition_D (x ⊞₂ (N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T)
  zero : K.good_sequence_condition_witness_weighted_valuation 0 0
def key_implies_structure : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → key_structure_main_implication_chain_2 K

structure extended_key_structure {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → integer_valued_function) a y e e' i i' c c', K.compatible_valuation_pair Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.compatible_valuation_pair Z a y e' i' c'
  mv : ∀ (Z : σ → integer_valued_function) a y e i c (g : exists_renaming_subgroup), (∀ α, Loc (Z α)) → K.compatible_valuation_pair Z a y e i c → K.compatible_valuation_pair (transformed_process g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → integer_valued_function) a y e i c, exists_nonvanishing_homogeneous Z Z' K.π → K.compatible_valuation_pair Z a y e (i + 1) c → K.compatible_valuation_pair Z' a y e i c
  box : ∀ (Z : σ → integer_valued_function) a b y y' e e' i c c', K.compatible_valuation_pair Z a y e i c → K.compatible_valuation_pair Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.compatible_valuation_pair Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → integer_valued_function) a y e i c (N : ℕ), K.compatible_valuation_pair Z a y e i c → K.compatible_valuation_pair Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  card_is_finite : ∀ (Z : σ → integer_valued_function) a y e i, K.cubic_dominated y → K.compatible_valuation_pair Z a y e i 1 → K.compatible_valuation_pair Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → integer_valued_function) i, K.compatible_valuation_pair Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.compatible_valuation_pair (Z ∘ f) b y e i c → K.compatible_valuation_pair Z a y e i c
  scaled_level_bound_from_approximation : ∀ (Z : σ → integer_valued_function) a y e i c, K.compatible_valuation_pair Z a y e i c → ultraproduct_transfer_framework.uniform_independent_approximation K.S Z y e (i * K.π) (c * K.μ)
def extended_key_implies_structure : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], extended_key_structure K σ

def existence_of_approximation_with_transfer : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → integer_valued_function) (z : σ → ℝ) (g : exists_renaming_subgroup),
  transcendence_basis_structure Z z 0 → (∀ α, K.growth_rate_param ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  good_tuple_structure_truncated_gauge_approximation K.S Z K.π 0 ∧ good_tuple_structure_truncated_gauge_approximation K.S Z (10 * K.π) 0 ∧ (exists_nonvanishing_homogeneous (transformed_process g Z) Z' K.π → good_tuple_structure_truncated_gauge_approximation K.S Z' (10 * K.π) 0)
def approximation_distance_bounds : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), good_tuple_structure_truncated_gauge_approximation K.S Z (10 * K.π) 0 → K.compatible_valuation_pair Z a y e i c → K.compatible_valuation_pair Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - kernel_induced_distance K.S a b| ≤ e + e' + 1 ∧
  |inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean - atom_collection K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * kernel_induced_distance K.S b 0 + e' * (kernel_induced_distance K.S a 0 + 2 * e) + 1 ∧
  |norm_from_origin y.shift_by_neg_mean - kernel_induced_distance K.S a 0| ≤ e ∧ |y.step_mean| ≤ e ∧ kernel_induced_distance K.S a a = 0

def existence_of_transfer_map_for_top_bot : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → integer_valued_function) (z : σ → ℝ), separates_points_by_algebra_maps top bot → Fintype.card B ≤ K.Q → transcendence_basis_structure Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.growth_rate_param) ≤ Real.exp (z (top β))) →
  ∃ g : exists_renaming_subgroup, exists_nonvanishing_homogeneous (transformed_process g Z) (ack_le_add_iter (flow_update top bot c) Z) (K.π / 4)
def approximation_invariance_under_transform : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), separates_points_by_algebra_maps top bot →
  (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) →
  (K.compatible_valuation_pair (ack_le_add_iter (flow_update top bot c) Z) a y e i m ↔ K.compatible_valuation_pair Z a y e i m)
def approximation_invariance_under_family_transform : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : dimension_parameters dep → integer_valued_function)
  (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.partition_block.fst_2 β) = 0) →
  (K.compatible_valuation_pair (G.derivation_wronskian_property_transfer dep z F) (ξ • G.wt dep s t) y e i m ↔ K.compatible_valuation_pair F (ξ • G.wt dep s t) y e i m)
def local_approximation_properties : Prop := ∀ {A : adelic_structure} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (pt : A.X q), (∀ α, Loc (Z α)) →
  inductive_step_bounded_approximation_arrays Z pt id 0 0 ∧ (∀ φ p δ p' δ', inductive_step_bounded_approximation_arrays Z pt φ p δ → p ≤ p' → δ ≤ δ' → inductive_step_bounded_approximation_arrays Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', inductive_step_bounded_approximation_arrays Z pt φ p δ → inductive_step_bounded_approximation_arrays Z pt φ' p' δ' → inductive_step_bounded_approximation_arrays Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (nonvanishing_specialization_derivation_wronskian_galois_invarian : A.X q), inductive_step_bounded_approximation_arrays Z pt φ p δ → inductive_step_bounded_approximation_arrays Z nonvanishing_specialization_derivation_wronskian_galois_invarian φ p (δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian)
def standard_approximation_step_bound : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.separation_data Z z α γ a y → K.S.almost_every_def K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.growth_rate_param ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → inductive_step_bounded_approximation_arrays (A := A) (q := q) Z ((A.pl q).scale_selection ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59)

def tower_evaluation_approximation_condition : Prop := ∀ {A : adelic_structure} (d : entropy_structure A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.joint_deficiency_lower_bound C → 1 ≤ R → k ≤ R → A.finite_step_range_condition x → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x R → A.sub_module_closure_inductive T → (A.pl q).atom_2 Λ = 0 →
  (A.pl q).atom_2 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (norm_from_origin x.shift_by_neg_mean + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * inner_product_form x.shift_by_neg_mean x.shift_by_neg_mean - δ * J * norm_from_origin x.shift_by_neg_mean ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -dual_weighted_def d q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤ X → dual_weighted_def d q Λ x ≤ Y →
  k * product_over_j d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean + (k : ℝ) ^ 2 / 2 + δ * (2 * norm_from_origin x.shift_by_neg_mean + k))
def subvariety_intersection_bound : Prop := ∀ {A : adelic_structure} (d : entropy_structure A) (J c nat_equiv_unit_finsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : exists_renaming_subgroup)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive K → (A.pl q).atom_2 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → product_over_j d q p T ≤ J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean + nat_equiv_unit_finsupp) →
  (∀ T, product_over_j d q Λ T + J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean x.shift_by_neg_mean - eL ≤ product_over_j d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  prime_excluded_weighted_sum_group_action_invariance A q S K ≤ J * c * valued_lattice.rel S K - product_over_j d q (g • Λ) S - product_over_j d q Λ K + 4 + 2 * nat_equiv_unit_finsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
