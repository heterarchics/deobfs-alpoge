module
public import Proofs.field_sieve_approximation_2
public import Proofs.entropy_distance_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

variable {q : ℕ} (β : L ≃ₐ[ℚ] L)

theorem repr_coefficient_eq_val (x : uniform_ball w.D q) (j : w.D) : (w.ext_galois_basis β).repr (inv_apply_2 (w.ext_galois_basis β) x) j = ((x j).val : ℤ) := by
  rw [inv_apply_2, Module.Basis.repr_sum_self]

theorem loc_preserved_under_map_field_sieve_construction {X : saturation_set → uniform_ball w.D q} (hX : Loc X) : Loc (w.twisted_module_map β X) :=
  hX.comp (inv_apply_2 (w.ext_galois_basis β))

theorem card_finite_type_eq_q_pow [NeZero q] : Fintype.card (uniform_ball w.D q) = q ^ Fintype.card w.D := by
  rw [Fintype.card_fun, ZMod.card]

theorem repr_map_injective [NeZero q] : Function.Injective (fun x : uniform_ball w.D q => inv_apply_2 (w.ext_galois_basis β) x) := by
  intro x y hxy
  funext j
  have h := w.repr_coefficient_eq_val β x j
  rw [show inv_apply_2 (w.ext_galois_basis β) x = inv_apply_2 (w.ext_galois_basis β) y from hxy, w.repr_coefficient_eq_val β y j] at h
  exact ZMod.val_injective _ (by exact_mod_cast h.symm)

theorem house_bound_by_card_times_q [NeZero q] (x : uniform_ball w.D q) :
    NumberField.house ((inv_apply_2 (w.ext_galois_basis β) x : 𝓞 L) : L) ≤ w.supported_by_K_only * Fintype.card w.D * q := by
  have hc : 0 ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have hj : ∀ j, (|(w.ext_galois_basis β).repr (inv_apply_2 (w.ext_galois_basis β) x) j| : ℝ) ≤ q := by
    intro j
    rw [w.repr_coefficient_eq_val β x j, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (ZMod.val_lt (x j)).le
  calc NumberField.house ((inv_apply_2 (w.ext_galois_basis β) x : 𝓞 L) : L)
      ≤ w.supported_by_K_only * ∑ j, (|(w.ext_galois_basis β).repr (inv_apply_2 (w.ext_galois_basis β) x) j| : ℝ) := (w.entropy_admissible.house β _).2
    _ ≤ w.supported_by_K_only * ∑ _j : w.D, (q : ℝ) := by gcongr with j _; exact hj j
    _ = w.supported_by_K_only * Fintype.card w.D * q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem norm_bound_by_q [NeZero q] (x : uniform_ball w.D q) : basis_repr_max_nat_abs (w.ext_galois_basis β) (inv_apply_2 (w.ext_galois_basis β) x) ≤ q := by
  refine Finset.sup_le fun j _ => ?_
  rw [w.repr_coefficient_eq_val β x j, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
