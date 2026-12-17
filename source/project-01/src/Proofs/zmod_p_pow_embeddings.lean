module

public import Proofs.smoothing_operator_variance
public import Proofs.ultraproduct_vanishing_tail

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

def even_embedding : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def odd_embedding : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev localization_at_prime_derivation_existence_localization (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev transfer_structure_congruence (p j : ℕ) := eventually_stabilizing_equiv (ZMod (p ^ (j + 1)))
abbrev lift_to_zmod_p_pow (a : localization_at_prime_derivation_existence_localization p j) : product_finite_type → ZMod (p ^ (j + 1)) := eval_2 _ even_embedding a
abbrev single_finsupp_probabilistic_independence_bounds (l : ℕ) : localization_at_prime_derivation_existence_localization p j := Finsupp.single l 1
abbrev adjugate_matrix_from_b (g : transfer_structure_congruence p j) (l : ℕ) : localization_at_prime_derivation_existence_localization p j := g.1 (single_finsupp_probabilistic_independence_bounds l)
def mk_pair_via_embedding (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : partition_block := ⟨sq_2 _ ι g, {valuation_subring_not_mem_iff (p ^ (j + 1)) (ι l)}⟩
def V_sum (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) : W.M.F :=
  box_finset_sum β.support fun l => tag_of ((mk_pair_via_embedding ι g l).top W) ((mk_pair_via_embedding ι g l).int_neg_primrec W) (β l)
def mf_from_group_finset (G : reduction_structure_residue_map_module_structure W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) : W.M.F := box_finset_sum s fun l => G.up (j + 1) (lift_to_zmod_p_pow (adjugate_matrix_from_b g l))
def mf_truncation (G : reduction_structure_residue_map_module_structure W j) (d : ℕ) : W.M.F := mf_from_group_finset G 1 (Finset.range d)
def shift_operator_data (p j d : ℕ) (σ : equiv_relabeling_as_monodromy_matrix) : Prop :=
  Renaming σ.1 (variable_set_upto_n (p ^ (j + 1)) even_embedding d ∪ variable_set_upto_n (p ^ (j + 1)) odd_embedding d) ∧ ∀ l < d,
    loc_rename σ (coeff_in_W_of_sum_mem (p ^ (j + 1)) (even_embedding l)) = (fun ω => coeff_in_W_of_sum_mem (p ^ (j + 1)) (even_embedding l) ω + coeff_in_W_of_sum_mem (p ^ (j + 1)) (odd_embedding l) ω) ∧
    loc_rename σ (coeff_in_W_of_sum_mem (p ^ (j + 1)) (odd_embedding l)) = coeff_in_W_of_sum_mem (p ^ (j + 1)) (odd_embedding l)
def independent_of_shifted (p j : ℕ) (u : W.M.F) : Prop := ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u ∧ ∀ l, valuation_subring_not_mem_iff (p ^ (j + 1)) (odd_embedding l) ∉ I
def independent_of_all (p j : ℕ) (u : W.M.F) : Prop := ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u ∧ ∀ l, valuation_subring_not_mem_iff (p ^ (j + 1)) l ∉ I
def exists_finite_dependent_set_avoiding_indices (p j : ℕ) {Δ : Type} (Z : product_finite_type → Δ) : Prop :=
  ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ∧ ∀ l, valuation_subring_not_mem_iff (p ^ (j + 1)) l ∉ I
def approximation_condition_probabilistic_independence_bounds (d : ℕ) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  independent_of_shifted p j u ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((partition_block.identity_basis (variable_set_upto_n (p ^ (j + 1)) even_embedding d)).top W) (indexed_module_construction W (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) u ∧
    ∀ σ, shift_operator_data p j d σ → σ • (u ⊞₂ V_sum W odd_embedding g β) = u ⊞₂ V_sum W odd_embedding g β
def eventually_approximation_probabilistic_independence_bounds (G : reduction_structure_residue_map_module_structure W j) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, approximation_condition_probabilistic_independence_bounds d g β u ∧ inner_product_def (mf_truncation G d) u = inner_product_def (mf_truncation G d) (V_sum W even_embedding g β)
def closure_approximable_set (G : reduction_structure_residue_map_module_structure W j) (g : transfer_structure_congruence p j) : Set W.M.F := closure {u | ∃ β, eventually_approximation_probabilistic_independence_bounds G g β u}
theorem exists_scalar_action_map (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : ∃ a : group_action_on_matroid (transfer_structure_congruence p j) W.M, ∀ g y, a.to_module_map g y = sq_2 _ even_embedding g • y :=
  ⟨group_action_on_matroid.comp ⟨W.act, W.log_bound_invariant⟩ (sq_2 _ even_embedding), fun _ _ => rfl⟩
def chosen_scalar_action_map (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : group_action_on_matroid (transfer_structure_congruence p j) W.M := (exists_scalar_action_map W j).choose
theorem module_action_eq_smul (g : transfer_structure_congruence p j) (y : W.M.F) : (chosen_scalar_action_map W j).to_module_map g y = sq_2 _ even_embedding g • y := (exists_scalar_action_map W j).choose_spec g y

end entropy_decomposition_determinant.probabilistic_independence_bounds
