module

public import Proofs.tensor_refinement
public import Proofs.exponentiation_tensor_bounds
public import Proofs.entropy_partition_subadditivity
public import Proofs.supported_path_algebra
import Proofs.delta_kernel_limits

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {I I' : Finset Nat_index_type} {x : path_x Nat_index_type} {j : ℕ}

theorem opaque_theorem_5 (hx : x.exact_normal_structure) : eventually_constant_on_set x (common_energy_set_of_element x) := delta_kernel_encoding.opaque_theorem_5 hx
theorem minimal_set_subset {E : Finset ℝ} (h : eventually_constant_on_set x E) : common_energy_set_of_element x ⊆ E := delta_kernel_encoding.minimal_set_subset h
theorem zero_element_is_zero : (canonical_energy_state I j path_x.zero_2).witt_vector_construction_2 := delta_kernel_encoding.zero_element_is_zero
theorem opaque_theorem_16 (hx : x.exact_normal_structure) {y : ℝ} (hy : 0 ≤ y) : (canonical_energy_state I j (truncated_shift x y)).Eqv ((canonical_energy_state I j x).loc_scale y) :=
  delta_kernel_encoding.opaque_theorem_16 hx hy
theorem eqv_reflexive : (canonical_energy_state I j x).rmk_dual.Eqv (canonical_energy_state I j x) := delta_kernel_encoding.eqv_reflexive
theorem opaque_theorem_18 (I : Finset Nat_index_type) (x : path_x Nat_index_type) : Tendsto (fun j => (canonical_energy_state I j x).max_distance) atTop (𝓝 0) :=
  delta_kernel_encoding.opaque_theorem_18 I x
theorem opaque_theorem_4 (F : Flat) {x y : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (hy : is_valid_indexed_element I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (computable_pair_computable_function_closure_5_2 s (canonical_energy_state I j y) (canonical_energy_state I j x)).ex F s ≤ B := delta_kernel_encoding.opaque_theorem_4 F hx hy hs

theorem opaque_theorem_7 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (path_x Nat_index_type × path_x Nat_index_type)) (a : ι → Tag (path_x Nat_index_type × path_x Nat_index_type)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, is_valid_indexed_element I (b k).c.1 ∧ is_valid_indexed_element I' (b k).c.2) (ha : ∀ i, is_valid_indexed_element I (a i).c.1 ∧ is_valid_indexed_element I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (onepoint_action 1 (fun k => (canonical_energy_state (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (canonical_energy_state (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (onepoint_action 1 (fun k => ((canonical_energy_state I j (b k).c.1).mul (canonical_energy_state I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((canonical_energy_state I j (a i).c.1).mul (canonical_energy_state I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := delta_kernel_encoding.opaque_theorem_7 F hd b a m hb ha hη

theorem opaque_theorem_13 (F : Flat) : ∃ r, flat_limit_convergence_indexed_norm_entropy_fiber_2 F r ∧ r.good_shift_structure := delta_kernel_encoding.opaque_theorem_13 F

theorem flat_limit_convergence_indexed_norm_entropy_fiber_2.rmk_dual {F F' : Flat} (hm : flat_equivalence F F') {r} (h : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r) : flat_limit_convergence_indexed_norm_entropy_fiber_2 F' r.rmk_dual :=
  delta_kernel_encoding.limit_function_transfer hm h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
