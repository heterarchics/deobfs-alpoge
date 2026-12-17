module

public import Proofs.p_adic_variance_bound
public import Proofs.ultrapower_asymptotic

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (tag_of)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

def even_embedding : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def odd_embedding : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev localization_at_prime_derivation_existence_localization (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev transfer_structure_congruence (p j : ℕ) := eventually_identity_linear_equiv_subgroup (ZMod (p ^ (j + 1)))
abbrev lift_to_zmod_p_pow (a : localization_at_prime_derivation_existence_localization p j) : saturation_set → ZMod (p ^ (j + 1)) := four_point_cayley_matrix _ even_embedding a
abbrev single_finsupp_probabilistic_independence_bounds (l : ℕ) : localization_at_prime_derivation_existence_localization p j := Finsupp.single l 1
abbrev apply_group_element_at_index (g : transfer_structure_congruence p j) (l : ℕ) : localization_at_prime_derivation_existence_localization p j := g.1 (single_finsupp_probabilistic_independence_bounds l)
def mk_pair_via_embedding (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (l : ℕ) : partition_block := ⟨t_pow_r_eq _ ι g, {trace_JAJA (p ^ (j + 1)) (ι l)}⟩
def mf_from_embedding_finsupp (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) : W.M.F :=
  span_of_finset_pairwise β.support fun l => tag_of ((mk_pair_via_embedding ι g l).top W) ((mk_pair_via_embedding ι g l).neg_2 W) (β l)
def lift_to_module_element (G : divisibility_structure W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) : W.M.F :=
  span_of_finset_pairwise s fun l => G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index g l))
def mf_truncation (G : divisibility_structure W j) (d : ℕ) : W.M.F := lift_to_module_element G 1 (Finset.range d)
def algebra_map_weight_structure (p j d : ℕ) (σ : equiv_relabeling_as_monodromy_matrix) : Prop :=
  Renaming σ.1 (character_set_range (p ^ (j + 1)) even_embedding d ∪ character_set_range (p ^ (j + 1)) odd_embedding d) ∧ ∀ l < d,
    loc_action σ (submodule_finite_support_basis (p ^ (j + 1)) (even_embedding l)) =
      (fun ω => submodule_finite_support_basis (p ^ (j + 1)) (even_embedding l) ω + submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding l) ω) ∧
    loc_action σ (submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding l)) = submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding l)
def independent_of_shifted (p j : ℕ) (u : W.M.F) : Prop := ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u ∧ ∀ l, trace_JAJA (p ^ (j + 1)) (odd_embedding l) ∉ I
def independent_of_all (p j : ℕ) (u : W.M.F) : Prop := ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u ∧ ∀ l, trace_JAJA (p ^ (j + 1)) l ∉ I
def exists_finite_dependent_set_avoiding_indices (p j : ℕ) {Δ : Type} (Z : saturation_set → Δ) : Prop :=
  ∃ I : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) ∧ ∀ l, trace_JAJA (p ^ (j + 1)) l ∉ I
def invariant_module_element (d : ℕ) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  independent_of_shifted p j u ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((partition_block.image_finset_under_embedding_dense_module_evaluation (character_set_range (p ^ (j + 1)) even_embedding d)).top W) (indexed_module_construction W (character_set_range (p ^ (j + 1)) even_embedding d)) u ∧
    ∀ σ, algebra_map_weight_structure p j d σ → σ • (u ⊞₂ mf_from_embedding_finsupp W odd_embedding g β) = u ⊞₂ mf_from_embedding_finsupp W odd_embedding g β
def eventually_approximation_probabilistic_independence_bounds (G : divisibility_structure W j) (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, invariant_module_element d g β u ∧ fin_sum_inclusion (mf_truncation G d) u = fin_sum_inclusion (mf_truncation G d) (mf_from_embedding_finsupp W even_embedding g β)
def closure_approximable_set (G : divisibility_structure W j) (g : transfer_structure_congruence p j) : Set W.M.F := closure {u | ∃ β, eventually_approximation_probabilistic_independence_bounds G g β u}
theorem existence_of_scalar_action_homomorphism (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) :
    ∃ a : group_action_on_matroid (transfer_structure_congruence p j) W.M, ∀ g y, a.to_module_map g y = t_pow_r_eq _ even_embedding g • y :=
  ⟨⟨W.act.preimage_2 _, fun _ => W.log_bound_invariant _⟩, fun _ _ => rfl⟩
def chosen_scalar_action_map (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : group_action_on_matroid (transfer_structure_congruence p j) W.M := (existence_of_scalar_action_homomorphism W j).choose
theorem scalar_action_homomorphism_evaluation (g : transfer_structure_congruence p j) (y : W.M.F) : (chosen_scalar_action_map W j).to_module_map g y = t_pow_r_eq _ even_embedding g • y :=
  (existence_of_scalar_action_homomorphism W j).choose_spec g y
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
