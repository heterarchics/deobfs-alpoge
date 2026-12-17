module

public import Proofs.fiber_extension_refinement
public import Proofs.shifted_convolution_exponent
public import Proofs.entropy_partition_bounds_2
public import Proofs.path_support_pairing_algebra
import Proofs.flat_val_limit

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {I I' : Finset Nat_index_type} {x : path_x Nat_index_type} {j : ℕ}

theorem x_has_min_set (hx : x.is_admissible_path_admissible_path_inner_product) : eventually_constant_on_set x (common_energy_set_of_element x) :=
  delta_kernel_encoding.x_has_min_set hx
theorem min_set_subset {E : Finset ℝ} (h : eventually_constant_on_set x E) : common_energy_set_of_element x ⊆ E :=
  delta_kernel_encoding.min_set_subset h
theorem triple_has_property : (canonical_energy_state I j path_x.zero_2).witt_vector_construction :=
  delta_kernel_encoding.triple_has_property
theorem equiv_shift_commutes (hx : x.is_admissible_path_admissible_path_inner_product) {y : ℝ} (hy : 0 ≤ y) :
    (canonical_energy_state I j (supported_smul x y)).Eqv ((canonical_energy_state I j x).scaling y) :=
  delta_kernel_encoding.equiv_shift_commutes hx hy
theorem equiv_reflexive_delta_kernel_encoding : (canonical_energy_state I j x).rmk_dual.Eqv (canonical_energy_state I j x) :=
  delta_kernel_encoding.equiv_reflexive_delta_kernel_encoding
theorem tendsto_norm_zero_x (I : Finset Nat_index_type) (x : path_x Nat_index_type) :
    Tendsto (fun j => (canonical_energy_state I j x).max_distance) atTop (𝓝 0) :=
  delta_kernel_encoding.tendsto_norm_zero_x I x
theorem eventually_bounded_ex (F : Flat) {x y : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (hy : is_valid_indexed_element I y)
    {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (shifted_pair s (canonical_energy_state I j y) (canonical_energy_state I j x)).ex F s ≤ B :=
  delta_kernel_encoding.eventually_bounded_ex F hx hy hs

theorem eventually_matrix_bound (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (path_x Nat_index_type × path_x Nat_index_type)) (a : ι → Tag (path_x Nat_index_type × path_x Nat_index_type)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, is_valid_indexed_element I (b k).c.1 ∧ is_valid_indexed_element I' (b k).c.2)
    (ha : ∀ i, is_valid_indexed_element I (a i).c.1 ∧ is_valid_indexed_element I' (a i).c.2) {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (onepoint_action 1 (fun k => (canonical_energy_state (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (canonical_energy_state (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (onepoint_action 1 (fun k => ((canonical_energy_state I j (b k).c.1).mul (canonical_energy_state I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((canonical_energy_state I j (a i).c.1).mul (canonical_energy_state I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P :=
  delta_kernel_encoding.eventually_matrix_bound F hd b a m hb ha hη

theorem exists_global_limit (F : Flat) : ∃ r, flat_limit_convergence_indexed_norm_entropy_fiber_3 F r ∧ r.rmk_exp_scaling :=
  delta_kernel_encoding.exists_global_limit F

theorem flat_limit_convergence_indexed_norm_entropy_fiber_3.rmk_dual {F F' : Flat} (hm : flat_second_coordinate_negation_equivalence F F') {r} (h : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r) :
    flat_limit_convergence_indexed_norm_entropy_fiber_3 F' r.rmk_dual :=
  delta_kernel_encoding.limit_preserved_under_morphism hm h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
