import Proofs.flow_update_sieve_parameters

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)

def parameter_bounds_statement : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sieve_data_structure_main_implication_chain_2 S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def conclusion_first_component : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sieve_data_structure_main_implication_chain_2 S b C J t Q → (extended_object S b J t Q).parameter_constraints_scaled_element_existence
def conclusion_second_component : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sieve_data_structure_main_implication_chain_2 S b C J t Q → (extended_object S b J t Q).approximation_with_degree_bound
def conclusion_third_component : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sieve_data_structure_main_implication_chain_2 S b C J t Q → (extended_object S b J t Q).step_forward_construction
def conclusion_fourth_component : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sieve_data_structure_main_implication_chain_2 S b C J t Q → (extended_object S b J t Q).step_backward_construction

structure good_kernel_structure_sieve_bilinear_intersection_axioms {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) : Prop where
  low : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 60 → K.S.main_arithmetic_geometry_results y
  mid : ∀ c y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ K.Q ^ 10 → K.approx_condition_D y
  main_implication_2 : ∀ y, K.approx_condition_D y → K.S.main_arithmetic_geometry_results y
  mono : ∀ c c' y, K.good_sequence_condition_witness_weighted_valuation c y → c ≤ c' → K.good_sequence_condition_witness_weighted_valuation c' y
  mv : ∀ (g : exists_renaming_subgroup) y, A.finite_step_range_condition y → d.D (g • y) = d.D y ∧ poly_resultant (g • y).shift_by_neg_mean = poly_resultant y.shift_by_neg_mean ∧ (∀ c, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c (g • y)) ∧
    (K.cubic_dominated y → K.cubic_dominated (g • y)) ∧ (K.approx_condition_D y → K.approx_condition_D (g • y))
  box : ∀ c c' y y', K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation c' y' → c + c' ≤ K.Q ^ 60 → K.good_sequence_condition_witness_weighted_valuation (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.good_sequence_condition_witness_weighted_valuation c y → K.good_sequence_condition_witness_weighted_valuation (N * c) ((N : ℝ≥0) • y)
  card_is_finite : ∀ y, A.finite_step_range_condition y → K.cubic_dominated y → K.good_sequence_condition_witness_weighted_valuation 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.good_sequence_condition_witness_weighted_valuation c y → A.sub_module_closure_inductive (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.sub_module_closure_inductive T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.good_sequence_condition_witness_weighted_valuation 1 x →
    K.approx_condition_D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) ∧ K.approx_condition_D (x ⊞₂ (N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T)
  zero : K.good_sequence_condition_witness_weighted_valuation 0 0
def all_kernels_are_good : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → good_kernel_structure_sieve_bilinear_intersection_axioms K

structure good_carry_structure {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → integer_valued_function) a y e e' i i' c c', K.circuit_decomposition_def Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.circuit_decomposition_def Z a y e' i' c'
  mv : ∀ (Z : σ → integer_valued_function) a y e i c (g : exists_renaming_subgroup), (∀ α, Loc (Z α)) → K.circuit_decomposition_def Z a y e i c → K.circuit_decomposition_def (transformed_process g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → integer_valued_function) a y e i c, twisted_all_steps_in_complement Z Z' K.π → K.circuit_decomposition_def Z a y e (i + 1) c → K.circuit_decomposition_def Z' a y e i c
  box : ∀ (Z : σ → integer_valued_function) a b y y' e e' i c c', K.circuit_decomposition_def Z a y e i c → K.circuit_decomposition_def Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.circuit_decomposition_def Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → integer_valued_function) a y e i c (N : ℕ), K.circuit_decomposition_def Z a y e i c → K.circuit_decomposition_def Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  card_is_finite : ∀ (Z : σ → integer_valued_function) a y e i, K.cubic_dominated y → K.circuit_decomposition_def Z a y e i 1 → K.circuit_decomposition_def Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → integer_valued_function) i, K.circuit_decomposition_def Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.circuit_decomposition_def (Z ∘ f) b y e i c → K.circuit_decomposition_def Z a y e i c
  scaled_level_bound_from_approximation : ∀ (Z : σ → integer_valued_function) a y e i c, K.circuit_decomposition_def Z a y e i c → ultraproduct_transfer_framework.algebraic_element_condition K.S Z y e (i * K.π) (c * K.μ)
def all_carry_structures_hold : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], good_carry_structure K σ

def existence_of_approximation_with_transfer : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → integer_valued_function) (z : σ → ℝ) (g : exists_renaming_subgroup),
  realizes_L Z z 0 → (∀ α, K.growth_rate_param ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  good_tuple_structure_truncated_gauge_approximation K.S Z K.π 0 ∧ good_tuple_structure_truncated_gauge_approximation K.S Z (10 * K.π) 0 ∧ (twisted_all_steps_in_complement (transformed_process g Z) Z' K.π → good_tuple_structure_truncated_gauge_approximation K.S Z' (10 * K.π) 0)
def approximation_distance_and_norm_bounds : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), good_tuple_structure_truncated_gauge_approximation K.S Z (10 * K.π) 0 → K.circuit_decomposition_def Z a y e i c → K.circuit_decomposition_def Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - kernel_induced_distance K.S a b| ≤ e + e' + 1 ∧
  |inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean - atom_collection K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * kernel_induced_distance K.S b 0 + e' * (kernel_induced_distance K.S a 0 + 2 * e) + 1 ∧
  |poly_resultant y.shift_by_neg_mean - kernel_induced_distance K.S a 0| ≤ e ∧ |y.step_mean| ≤ e ∧ kernel_induced_distance K.S a a = 0

def existence_of_transfer_map_for_top_bot : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.parameter_constraints_scaled_element_existence → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → integer_valued_function) (z : σ → ℝ), separates_points_by_algebra_maps top bot → Fintype.card B ≤ K.Q → realizes_L Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.growth_rate_param) ≤ Real.exp (z (top β))) →
  ∃ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice (flow_update top bot c) Z) (K.π / 4)
def approximation_invariance_under_transform : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), separates_points_by_algebra_maps top bot →
  (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) →
  (K.circuit_decomposition_def (canonical_choice (flow_update top bot c) Z) a y e i m ↔ K.circuit_decomposition_def Z a y e i m)
def weight_substitution_preserves_approximation_sieve_bilinear_intersection_axioms : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : almost_commutes_with_matrix dep → integer_valued_function)
  (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.partition_block.fst_2 β) = 0) →
  (K.circuit_decomposition_def (G.step_update dep z F) (ξ • G.wt dep s t) y e i m ↔ K.circuit_decomposition_def F (ξ • G.wt dep s t) y e i m)
def approximation_relation_basic_properties : Prop := ∀ {A : adelic_structure} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (pt : A.X q), (∀ α, Loc (Z α)) →
  inductive_step_bounded_approximation_arrays Z pt id 0 0 ∧ (∀ φ p δ p' δ', inductive_step_bounded_approximation_arrays Z pt φ p δ → p ≤ p' → δ ≤ δ' → inductive_step_bounded_approximation_arrays Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', inductive_step_bounded_approximation_arrays Z pt φ p δ → inductive_step_bounded_approximation_arrays Z pt φ' p' δ' → inductive_step_bounded_approximation_arrays Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (nonvanishing_specialization_derivation_wronskian_galois_invarian : A.X q), inductive_step_bounded_approximation_arrays Z pt φ p δ → inductive_step_bounded_approximation_arrays Z nonvanishing_specialization_derivation_wronskian_galois_invarian φ p (δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian)
def separation_implies_approximation_existence : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.separation_data Z z α γ a y → K.S.almost_every_def K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.growth_rate_param ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → inductive_step_bounded_approximation_arrays (A := A) (q := q) Z ((A.pl q).scale_selection ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59)

def height_bound_with_logarithmic_terms : Prop := ∀ {A : adelic_structure} (d : entropy_structure A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.triangle_and_distance_bounds C → 1 ≤ R → k ≤ R → A.finite_step_range_condition x → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x R → A.sub_module_closure_inductive T → (A.pl q).atom_2 Λ = 0 →
  (A.pl q).atom_2 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (poly_resultant x.shift_by_neg_mean + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * inner_product_form x.shift_by_neg_mean x.shift_by_neg_mean - δ * J * poly_resultant x.shift_by_neg_mean ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -dual_weighted_def d q Λ (x ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) ≤ X → dual_weighted_def d q Λ x ≤ Y →
  k * local_height d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean x.shift_by_neg_mean + (k : ℝ) ^ 2 / 2 + δ * (2 * poly_resultant x.shift_by_neg_mean + k))
def bilinear_form_bound_with_group_action : Prop := ∀ {A : adelic_structure} (d : entropy_structure A) (J c nat_equiv_unit_finsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : exists_renaming_subgroup)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive K → (A.pl q).atom_2 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → local_height d q p T ≤ J * inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean x.shift_by_neg_mean + nat_equiv_unit_finsupp) →
  (∀ T, local_height d q Λ T + J * inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean x.shift_by_neg_mean - eL ≤ local_height d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  prime_excluded_weighted_sum_group_action_invariance A q S K ≤ J * c * valued_lattice.rel S K - local_height d q (g • Λ) S - local_height d q Λ K + 4 + 2 * nat_equiv_unit_finsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end bounded_height_framework.E.ultrafilter_data
