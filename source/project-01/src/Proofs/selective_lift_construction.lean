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
  box_finset_sum (Finset.range d) fun l => if l ∈ s then lift_one_plus G (lift_to_zmod_p_pow (adjugate_matrix_from_b g l)) else G.up (j + 1) (lift_to_zmod_p_pow (adjugate_matrix_from_b g l))
def sc_good_map_lattice (g : transfer_structure_congruence p j) (s : Finset ℕ) (d : ℕ) (indexing_structure : Submodule (ZMod p) (finsupp_zmod_p p)) : Prop :=
  eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d ∧ s ⊆ Finset.range d ∧ indexing_structure = Submodule.span (ZMod p) ((fun l => reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g l)) '' s)
open Classical in
def choose_good_lift (G : reduction_structure_residue_map_module_structure W j) (indexing_structure : Submodule (ZMod p) (finsupp_zmod_p p)) (d : ℕ) : W.M.F :=
  if h : ∃ log2_color_count : transfer_structure_congruence p j × Finset ℕ, sc_good_map_lattice log2_color_count.1 log2_color_count.2 d indexing_structure then selective_lift G h.choose.1 h.choose.2 d else 0
def adjoint_pair_cyclic_intertwiner_eigenvector (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (finsupp_zmod_p p) := Finsupp.supported _ _ (Finset.range d : Set ℕ)
def canonical_lift (G : reduction_structure_residue_map_module_structure W j) (d : ℕ) : W.M.F := choose_good_lift G (adjoint_pair_cyclic_intertwiner_eigenvector p d) d
def diagonal_plus_convolution_lift (D : dense_data_structure W) (η l : ℝ) (g : transfer_structure_congruence p j) (d : ℕ) : W.M.F :=
  box_finset_sum (Finset.range d) (fun i => prime_ideal_containment_set D η l j (lift_to_zmod_p_pow (adjugate_matrix_from_b g i))) ⊞₂ indexed_module_construction W (variable_set_upto_n (p ^ (j + 1)) even_embedding d)
def kernel_constrained_lift (D : dense_data_structure W) (η l : ℝ) (G : reduction_structure_residue_map_module_structure W j) (g : transfer_structure_congruence p j) (φ : complex_structure_matrix p) (d : ℕ) : W.M.F :=
  choose_good_lift G (LinearMap.ker φ ⊓ adjoint_pair_cyclic_intertwiner_eigenvector p d) d ⊞₂ diagonal_plus_convolution_lift D η l g d
open Classical in
def eventually_vanishing_lift (D : dense_data_structure W) (η l : ℝ) (G : reduction_structure_residue_map_module_structure W j) (φ : complex_structure_matrix p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then kernel_constrained_lift D η l G 1 φ h.choose else 0

end entropy_decomposition_determinant.probabilistic_independence_bounds
