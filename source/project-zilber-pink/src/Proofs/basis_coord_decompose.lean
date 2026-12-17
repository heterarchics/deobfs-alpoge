module
public import Proofs.bijective_modular_split

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds
open entropy_decomposition_determinant probabilistic_independence_bounds additive_combinatorics_sieve.Field

theorem basis_coordinate_decomposition {O : Type} [CommRing O] {D : Type} [Fintype D] {rho_image_in_adjoin v' q : ℕ} [NeZero rho_image_in_adjoin] [NeZero v']
    [NeZero q] (hq : q = rho_image_in_adjoin * v') (b : Module.Basis D ℤ O) (x : uniform_ball D q) :
    inv_apply_2 b x = inv_apply_2 b (truncation_to_zmod rho_image_in_adjoin x) + (rho_image_in_adjoin : O) * inv_apply_2 b (quotient_mod_v rho_image_in_adjoin v' x) := by
  classical
  simp only [inv_apply_2, truncation_to_zmod, quotient_mod_v, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlt : (x c).val / rho_image_in_adjoin < v' := by
    have h1 : (x c).val < rho_image_in_adjoin * v' := lt_of_lt_of_eq (ZMod.val_lt (x c)) hq
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero rho_image_in_adjoin)]
    exact lt_of_lt_of_eq h1 (mul_comm _ _)
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hn : (((x c).val : ℕ) : O) = (((x c).val % rho_image_in_adjoin : ℕ) : O) + (rho_image_in_adjoin : O) * (((x c).val / rho_image_in_adjoin : ℕ) : O) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  rw [hn]
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds
