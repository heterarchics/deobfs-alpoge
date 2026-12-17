module
public import Proofs.bijective_modular_split

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds
open entropy_decomposition_determinant probabilistic_independence_bounds additive_combinatorics_sieve.Field

theorem basis_coordinate_decomposition {O : Type} [CommRing O] {D : Type} [Fintype D] {bounding_function_computation_height_and_lattice_definitions v' q : ℕ} [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero v']
    [NeZero q] (hq : q = bounding_function_computation_height_and_lattice_definitions * v') (b : Module.Basis D ℤ O) (x : vec_mod_q D q) :
    lift_vec_to_O b x = lift_vec_to_O b (reduce_mod_n bounding_function_computation_height_and_lattice_definitions x) + (bounding_function_computation_height_and_lattice_definitions : O) * lift_vec_to_O b (quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' x) := by
  classical
  simp only [lift_vec_to_O, reduce_mod_n, quotient_mod_v, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlt : (x c).val / bounding_function_computation_height_and_lattice_definitions < v' := by
    have h1 : (x c).val < bounding_function_computation_height_and_lattice_definitions * v' := lt_of_lt_of_eq (ZMod.val_lt (x c)) hq
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero bounding_function_computation_height_and_lattice_definitions)]
    exact lt_of_lt_of_eq h1 (mul_comm _ _)
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hn : (((x c).val : ℕ) : O) = (((x c).val % bounding_function_computation_height_and_lattice_definitions : ℕ) : O) + (bounding_function_computation_height_and_lattice_definitions : O) * (((x c).val / bounding_function_computation_height_and_lattice_definitions : ℕ) : O) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  rw [hn]
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds
