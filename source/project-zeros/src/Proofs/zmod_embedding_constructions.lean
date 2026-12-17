module

public import Proofs.padic_function_variance
public import Proofs.ultrapower_asymptotic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

def even_embedding : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def odd_embedding : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev finsupp_zmod_p_pow (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev transfer_structure_congruence (p j : ℕ) := eventually_identity_linear_equiv_subgroup (ZMod (p ^ (j + 1)))
abbrev lift_to_zmod_p_pow (a : finsupp_zmod_p_pow p j) : product_finite_type → ZMod (p ^ (j + 1)) := submodule_x _ even_embedding a
abbrev single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p j := Finsupp.single l 1
abbrev no_bad_pair_up_to_r (g : transfer_structure_congruence p j) (l : ℕ) : finsupp_zmod_p_pow p j := g.1 (single_finsupp_probabilistic_independence_bounds l)
def mk_pair_via_embedding (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : partition_block := ⟨density_x _ ι g, {index_split (p ^ (j + 1)) (ι l)}⟩
def V_sum (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) : W.M.F :=
  span_of_finset_pairwise β.support fun l => tag_of ((mk_pair_via_embedding ι g l).top W) ((mk_pair_via_embedding ι g l).tag_negate W) (β l)
def lift_to_module_element (G : modular_function_space W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) : W.M.F :=
  span_of_finset_pairwise s fun l => G.up (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g l))
def mf_truncation (G : modular_function_space W j) (d : ℕ) : W.M.F := lift_to_module_element G 1 (Finset.range d)
def renaming_decomposition_property (p j d : ℕ) (σ : equiv_relabeling_as_monodromy_matrix) : Prop :=
  Renaming σ.1 (character_set_range (p ^ (j + 1)) even_embedding d ∪ character_set_range (p ^ (j + 1)) odd_embedding d) ∧ ∀ l < d,
    loc_action σ (crt_push_filter (p ^ (j + 1)) (even_embedding l)) =
      (fun ω => crt_push_filter (p ^ (j + 1)) (even_embedding l) ω + crt_push_filter (p ^ (j + 1)) (odd_embedding l) ω) ∧
    loc_action σ (crt_push_filter (p ^ (j + 1)) (odd_embedding l)) = crt_push_filter (p ^ (j + 1)) (odd_embedding l)
def independent_of_shifted (p j : ℕ) (u : W.M.F) : Prop := ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u ∧ ∀ l, index_split (p ^ (j + 1)) (odd_embedding l) ∉ I
def independent_of_all (p j : ℕ) (u : W.M.F) : Prop := ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u ∧ ∀ l, index_split (p ^ (j + 1)) l ∉ I
def exists_finite_dependent_set_avoiding_indices (p j : ℕ) {Δ : Type} (Z : product_finite_type → Δ) : Prop :=
  ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ∧ ∀ l, index_split (p ^ (j + 1)) l ∉ I
def invariant_module_element (d : ℕ) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  independent_of_shifted p j u ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((partition_block.identity_basis (character_set_range (p ^ (j + 1)) even_embedding d)).top W) (indexed_module_construction W (character_set_range (p ^ (j + 1)) even_embedding d)) u ∧
    ∀ σ, renaming_decomposition_property p j d σ → σ • (u ⊞₂ V_sum W odd_embedding g β) = u ⊞₂ V_sum W odd_embedding g β
def eventually_approximation_probabilistic_independence_bounds (G : modular_function_space W j) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, invariant_module_element d g β u ∧ inner_product_form (mf_truncation G d) u = inner_product_form (mf_truncation G d) (V_sum W even_embedding g β)
def closure_approximable_set (G : modular_function_space W j) (g : transfer_structure_congruence p j) : Set W.M.F := closure {u | ∃ β, eventually_approximation_probabilistic_independence_bounds G g β u}
theorem existence_of_scalar_action_homomorphism (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) :
    ∃ a : group_action_on_matroid (transfer_structure_congruence p j) W.M, ∀ g y, a.to_module_map g y = density_x _ even_embedding g • y :=
  ⟨⟨W.act.preimage_2 _, fun _ => W.log_bound_invariant _⟩, fun _ _ => rfl⟩
def chosen_scalar_action_map (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : group_action_on_matroid (transfer_structure_congruence p j) W.M := (existence_of_scalar_action_homomorphism W j).choose
theorem scalar_action_homomorphism_evaluation (g : transfer_structure_congruence p j) (y : W.M.F) : (chosen_scalar_action_map W j).to_module_map g y = density_x _ even_embedding g • y :=
  (existence_of_scalar_action_homomorphism W j).choose_spec g y
end entropy_decomposition_determinant.probabilistic_independence_bounds
