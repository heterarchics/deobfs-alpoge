module

public import Proofs.adjugate_matrix_norm_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

def selective_lift (G : reduction_structure_residue_map_module_structure W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  box_finset_sum (Finset.range d) fun l => if l ∈ s then lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g l)) else G.up (j + 1) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g l))
def sc_good_map_lattice (g : transfer_structure_congruence p j) (s : Finset ℕ) (d : ℕ) (term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)) : Prop :=
  eventually_stabilizing_equiv.stabilized_up_to_n g d ∧ s ⊆ Finset.range d ∧ term_index_type = Submodule.span (ZMod p) ((fun l => reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g l)) '' s)
open Classical in
def choose_good_lift (G : reduction_structure_residue_map_module_structure W j) (term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)) (d : ℕ) : W.M.F :=
  if h : ∃ log2_color_count : transfer_structure_congruence p j × Finset ℕ, sc_good_map_lattice log2_color_count.1 log2_color_count.2 d term_index_type then selective_lift G h.choose.1 h.choose.2 d else 0
def transitive_property_def (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (finsupp_zmod_p p) := Finsupp.supported _ _ (Finset.range d : Set ℕ)
def canonical_lift (G : reduction_structure_residue_map_module_structure W j) (d : ℕ) : W.M.F := choose_good_lift G (transitive_property_def p d) d
def diagonal_plus_convolution_lift (D : dense_data_structure W) (η l : ℝ) (g : transfer_structure_congruence p j) (d : ℕ) : W.M.F :=
  box_finset_sum (Finset.range d) (fun i => computable_function_closure_3 D η l j (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) ⊞₂ indexed_module_construction W (variable_set_upto_n (p ^ (j + 1)) even_embedding d)
def kernel_constrained_lift (D : dense_data_structure W) (η l : ℝ) (G : reduction_structure_residue_map_module_structure W j) (g : transfer_structure_congruence p j) (φ : witt_vector_height_bounds p) (d : ℕ) : W.M.F :=
  choose_good_lift G (LinearMap.ker φ ⊓ transitive_property_def p d) d ⊞₂ diagonal_plus_convolution_lift D η l g d
open Classical in
def eventually_vanishing_lift (D : dense_data_structure W) (η l : ℝ) (G : reduction_structure_residue_map_module_structure W j) (φ : witt_vector_height_bounds p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then kernel_constrained_lift D η l G 1 φ h.choose else 0

end entropy_decomposition_determinant.probabilistic_independence_bounds
