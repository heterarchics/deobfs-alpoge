module

public import Proofs.bilinear_independence_bounds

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

def modify_mf_on_subset (G : divisibility_structure W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  span_of_finset_pairwise (Finset.range d) fun l => if l ∈ s then lift_one_plus G (lift_to_zmod_p_pow (apply_group_element_at_index g l)) else G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index g l))

def good_pair_condition_probabilistic_independence_bounds_4 (g : transfer_structure_congruence p j) (s : Finset ℕ) (d : ℕ) (cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)) : Prop :=
  eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d ∧ s ⊆ Finset.range d ∧ cartan_matrix_condition = Submodule.span (ZMod p) ((fun l => reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g l)) '' s)

open Classical in
def select_good_mf (G : divisibility_structure W j) (cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)) (d : ℕ) : W.M.F :=
  if h : ∃ log2_color_count : transfer_structure_congruence p j × Finset ℕ, good_pair_condition_probabilistic_independence_bounds_4 log2_color_count.1 log2_color_count.2 d cartan_matrix_condition then modify_mf_on_subset G h.choose.1 h.choose.2 d else 0

def local_data_structure_p_adic_valuation_galois_2 (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (finsupp_zmod_p p) :=
  Finsupp.supported _ _ (Finset.range d : Set ℕ)

def canonical_truncated_mf (G : divisibility_structure W j) (d : ℕ) : W.M.F := select_good_mf G (local_data_structure_p_adic_valuation_galois_2 p d) d

def shifted_mf_with_correction (D : dense_data_structure W) (η l : ℝ) (g : transfer_structure_congruence p j) (d : ℕ) : W.M.F :=
  span_of_finset_pairwise (Finset.range d) (fun i => has_relatively_compact_range D η l j (lift_to_zmod_p_pow (apply_group_element_at_index g i))) ⊞₂ indexed_module_construction W (character_set_range (p ^ (j + 1)) even_embedding d)

def kernel_constrained_mf (D : dense_data_structure W) (η l : ℝ) (G : divisibility_structure W j) (g : transfer_structure_congruence p j) (φ : complex_structure_matrix p) (d : ℕ) : W.M.F :=
  select_good_mf G (LinearMap.ker φ ⊓ local_data_structure_p_adic_valuation_galois_2 p d) d ⊞₂ shifted_mf_with_correction D η l g d

open Classical in
def eventually_vanishing_lift (D : dense_data_structure W) (η l : ℝ) (G : divisibility_structure W j) (φ : complex_structure_matrix p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then kernel_constrained_mf D η l G 1 φ h.choose else 0

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
