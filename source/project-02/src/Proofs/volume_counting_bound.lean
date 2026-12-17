import Proofs.exponential_bound_expressions
import Proofs.equidistribution_teichmuller

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

abbrev count_in_set {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)

def uniform_property_below_epsilon {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : full_setup_structure dep → ℝ → Prop) : Prop :=
  ∀ S : full_setup_structure dep, S.P.ε ≤ ε₀ → Q S C

def volume_growth_bound : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (simplex_x B (N + s)) ≤ (1 + base_exp_two_b_pow_b (Fintype.card B) * (s / N)) * volume.real (simplex_x B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (is_wth_power_form τ (c + s) (N + s)) ≤ volume.real (is_wth_power_form τ c N) + base_exp_two_b_pow_b (Fintype.card B) * (s / N) * volume.real (simplex_x B N)

def existence_of_solution_pair_correlation_complexity : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  uniform_property_below_epsilon dep (linear_bound_13b_plus_1 (count_in_set dep)) 1 fun S C => ∃ t, S.good_element_structure_derivation_valuation_approximation t C

def counting_volume_sandwich : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : full_setup_structure dep),
  S.weighted_product_of_powers * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤
    (adjoin_element_of_sequence (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((adjoin_element_of_sequence (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.weighted_product_of_powers * ((1 + combined_param (count_in_set dep) * S.P.ε) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N))

def volume_approximation_existence : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : full_setup_structure dep), ∃ V' : ℝ,
  S.weighted_product_of_powers * V' ≤ (adjoin_element_of_sequence (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ∧
  (1 - scaled_exp_8b (count_in_set dep) * S.P.ε) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤ V'

def shifted_volume_bound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : full_setup_structure dep)
  (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c : ℝ), valuation_counting_bounds.nnreal_weighted_index τ →
  valuation_counting_bounds.flat_energy S τ (c + 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) ≤
    valuation_counting_bounds.flat_energy S τ c S.P.N + scaled_exp_8b_alt (count_in_set dep) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P

def solution_count_bound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : full_setup_structure dep) t,
  S.good_element_structure_derivation_valuation_approximation t C₀ → ∀ (τ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) (c c' : ℝ), valuation_counting_bounds.nnreal_weighted_index τ →
  c + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤ c' + 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ →
  valuation_counting_bounds.haar_measure_def S τ c * neg_log (S.stab_sup_pi t) ≤ valuation_counting_bounds.flat_energy S τ c' S.P.N + bound_with_abs_C0 (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P

def uniform_counting_error : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_property_below_epsilon dep (bound_expr (count_in_set dep) C₀) 1 fun S C => ∀ t, S.good_element_structure_derivation_valuation_approximation t C₀ →
    |Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) * neg_log (S.stab_sup_pi t) - S.X.relative_measure_of_cell_submodule S.P| ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P

def uniform_lattice_index_error : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_property_below_epsilon dep (bound_expr_2 (count_in_set dep) C₀) 1 fun S C => ∀ t, S.good_element_structure_derivation_valuation_approximation t C₀ →
    neg_log (⊤ : S.m.N.Sub Unit) - neg_log (((S.stab_sup_pi t).pow _).sub_matrix_map S.evaluated_function ⊔ S.m.lift (S.X.computable_with_exp_bound S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P

def uniform_interval_count_error {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  uniform_property_below_epsilon dep C ε₀ fun S C => ∀ t, S.good_element_structure_derivation_valuation_approximation t C₀ → ∀ Z, S.X.computable_with_exp_bound S.P ≤ Z → Z ≤ S.X.M S.P →
    |neg_log (S.sub_with_lift t Z) - (neg_log Z - neg_log (S.X.computable_with_exp_bound S.P))| ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P

def main_density_estimate_pair_correlation_complexity : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_interval_count_error dep C₀ (sum_of_bounds (count_in_set dep) C₀) 1

def main_bound_with_z_theta : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_property_below_epsilon dep (total_bound (count_in_set dep) C₀) 1 fun S C => ∀ t, S.good_element_structure_derivation_valuation_approximation t C₀ → ∀ z T θ, (gen_set_at_j dep T).Nonempty →
    valued_lattice.join_meet_val_diff (S.sub_with_lift t (S.sub_from_integer_weights z T θ)) (S.submodule_from_submodule t (S.submodule_from_integer_weights_linear z T θ)) ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P

def main_bound_with_weights : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_property_below_epsilon dep (total_bound_2 (count_in_set dep) C₀) 1 fun S C => ∀ t, S.good_element_structure_derivation_valuation_approximation t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, 1 / 2 ≤ ω β.1.1) →
    valued_lattice.join_meet_val_diff (S.sub_with_lift t (S.sub_from_real_weights ω γ)) (S.submodule_from_submodule t (S.submodule_from_real_weights_linear ω γ)) ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P

def pair_correlation_bound {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  uniform_property_below_epsilon dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : boolean_formula α),
    (x.holds_free_lattice_evaluation fun a => S.Pair (Z a) (b a)) → (y.holds_free_lattice_evaluation fun a => S.Pair (Z a) (b a)) →
    |valued_lattice.rel (x.eval Z) (y.eval Z) - S.X.relative_measure_of_cell_submodule S.P * (relative_rank_complement (x.eval b) (y.eval b) /
      Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N))| ≤ C * (expression_node_count x + expression_node_count y) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P

def pair_correlation_estimate_exists : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), pair_correlation_bound dep (max_bound_times_six (count_in_set dep)) 1

def parameter_existence_with_volume : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < sigma_bound (Fintype.card B) n ε ∧ 0 < scaled_product_pair_correlation_complexity (Fintype.card B) n ε ∧
  ∀ σ, epsilon_factor (Fintype.card B) n ε ≤ σ → ∃ P : sieve_parameter_conditions, P.A = sigma_bound (Fintype.card B) n ε * σ ∧
    P.N = ε / sigma_bound (Fintype.card B) n ε * σ ∧ P.R = threshold_max_pair_correlation_complexity (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.valid_encoding_structure_conditional_midpoint_protocol j (σ ^ 2) ∧ scaled_product_pair_correlation_complexity (Fintype.card B) n ε ≤ P.r * volume.real (simplex_x B P.N)

def hypothesis_a_is_volume_growth_bound : Prop := volume_growth_bound
def hypothesis_b_is_existence_of_solution : Prop := existence_of_solution_pair_correlation_complexity
def implication_volume_growth_to_counting_sandwich : Prop := volume_growth_bound → counting_volume_sandwich
def implication_volume_growth_to_approximation_existence : Prop := volume_growth_bound → volume_approximation_existence
def implication_volume_growth_to_shifted_volume_bound : Prop := volume_growth_bound → shifted_volume_bound
def implication_shifted_volume_to_solution_count_bound : Prop := shifted_volume_bound → solution_count_bound
def implication_counting_sandwich_to_uniform_error : Prop := counting_volume_sandwich → uniform_counting_error
def implication_approximation_to_lattice_index_error : Prop := volume_approximation_existence → uniform_lattice_index_error
def implication_chain_to_main_1 : Prop := uniform_counting_error → uniform_lattice_index_error → main_density_estimate_pair_correlation_complexity
def implication_chain_to_main_2 : Prop := main_density_estimate_pair_correlation_complexity → shifted_volume_bound → solution_count_bound → main_bound_with_z_theta
def condition_a_implies_main_density : Prop := main_density_estimate_pair_correlation_complexity → uniform_counting_error → solution_count_bound → main_bound_with_weights
def condition_b_implies_main_bound : Prop := existence_of_solution_pair_correlation_complexity → main_bound_with_z_theta → main_bound_with_weights → main_density_estimate_pair_correlation_complexity → uniform_counting_error → pair_correlation_estimate_exists

end bounded_height_framework.E.pair_correlation_complexity
