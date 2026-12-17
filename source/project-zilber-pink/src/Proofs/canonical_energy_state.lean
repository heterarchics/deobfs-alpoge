module

public import Proofs.fiber_extension_refinement
public import Proofs.shifted_convolution_exponent
public import Proofs.entropy_partition_bounds
public import Proofs.path_support_pairing_algebra
import Proofs.flat_val_limit

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {I I' : Finset Nat_index_type} {x : path_x Nat_index_type} {j : ℕ}

theorem opaque_theorem_3 (hx : x.exact_normal_structure) : eventually_constant_on_set x (commutator_span x) := delta_kernel_encoding.opaque_theorem_3 hx
theorem opaque_theorem_9 {E : Finset ℝ} (h : eventually_constant_on_set x E) : commutator_span x ⊆ E := delta_kernel_encoding.opaque_theorem_9 h
theorem property_holds_for_default : (canonical_energy_state I j path_x.integrable_zero_2).witt_vector_construction := delta_kernel_encoding.property_holds_for_default
theorem opaque_theorem_14 (hx : x.exact_normal_structure) {y : ℝ} (hy : 0 ≤ y) : (canonical_energy_state I j (supported_smul x y)).Eqv ((canonical_energy_state I j x).scaling y) :=
  delta_kernel_encoding.opaque_theorem_14 hx hy
theorem opaque_theorem_10 : (canonical_energy_state I j x).swap_parity_below_bound.Eqv (canonical_energy_state I j x) := delta_kernel_encoding.opaque_theorem_10
theorem tendsto_norm_to_zero (I : Finset Nat_index_type) (x : path_x Nat_index_type) : Tendsto (fun j => (canonical_energy_state I j x).max_distance) atTop (𝓝 0) :=
  delta_kernel_encoding.tendsto_norm_to_zero I x
theorem opaque_theorem_2 (F : Flat) {x y : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (hy : is_valid_indexed_element I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (pair_height_add s (canonical_energy_state I j y) (canonical_energy_state I j x)).ex F s ≤ B := delta_kernel_encoding.opaque_theorem_2 F hx hy hs

theorem opaque_theorem_5 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (path_x Nat_index_type × path_x Nat_index_type)) (a : ι → Tag (path_x Nat_index_type × path_x Nat_index_type)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, is_valid_indexed_element I (b k).c.1 ∧ is_valid_indexed_element I' (b k).c.2) (ha : ∀ i, is_valid_indexed_element I (a i).c.1 ∧ is_valid_indexed_element I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (onepoint_action 1 (fun k => (canonical_energy_state (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (canonical_energy_state (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (onepoint_action 1 (fun k => ((canonical_energy_state I j (b k).c.1).mul (canonical_energy_state I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((canonical_energy_state I j (a i).c.1).mul (canonical_energy_state I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := delta_kernel_encoding.opaque_theorem_5 F hd b a m hb ha hη

theorem exists_global_limit (F : Flat) : ∃ r, flat_limit_convergence_indexed_norm_entropy_fiber_3 F r ∧ r.good_shift_structure := delta_kernel_encoding.exists_global_limit F

theorem flat_limit_convergence_indexed_norm_entropy_fiber_3.swap_parity_below_bound {F F' : Flat} (hm : flat_second_coordinate_negation_equivalence F F') {r} (h : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r) : flat_limit_convergence_indexed_norm_entropy_fiber_3 F' r.swap_parity_below_bound :=
  delta_kernel_encoding.limit_preserved_under_morphism hm h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
