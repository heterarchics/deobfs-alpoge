module

public import Proofs.measure_lift_carry_bounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates.frame_kappa_formula
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem basis_repr_rounding (b : Module.Basis D ℤ O) {n : ℕ} (x : vec_mod_q D n) (j : D) :
    b.repr (additive_combinatorics_sieve.Field.lift_vec_to_O b x) j = ((x j).val : ℤ) := by
  unfold additive_combinatorics_sieve.Field.lift_vec_to_O
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem coeff_reduction_divisor (b : Module.Basis D ℤ O) {n : ℕ} (a : ℕ) (x : vec_mod_q D n) :
    basis_repr_to_zmod b a (additive_combinatorics_sieve.Field.lift_vec_to_O b x) = fun k => (((x k).val : ℕ) : ZMod a) := by
  funext k
  simp only [basis_repr_to_zmod, basis_repr_rounding]
  push_cast
  rfl

theorem norm_bound_by_q (b : Module.Basis D ℤ O) {s : ℕ} [NeZero s] (x : vec_mod_q D s) : basis_repr_max_nat_abs b (additive_combinatorics_sieve.Field.lift_vec_to_O b x) ≤ s := by
  unfold basis_repr_max_nat_abs
  refine Finset.sup_le fun k _ => ?_
  rw [basis_repr_rounding, Int.natAbs_natCast]
  exact (ZMod.val_lt (x k)).le

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates.frame_kappa_formula

end
