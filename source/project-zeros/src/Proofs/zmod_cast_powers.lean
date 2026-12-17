module
public import Proofs.modular_gauss_sum_operations
public import Proofs.elliptic_crt_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence.zmod_crt_matrix_action

theorem zmod_val_cast_divisor {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    ((a.val : ℕ) : ZMod m) = ZMod.castHom h (ZMod m) a := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem P_pow_r_divides_top (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r ∣ E.top :=
  pow_dvd_pow _ hr

theorem top_factors_as_P_pow_r_times_quotient (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.top = E.P ^ r * E.complement_power r := by
  unfold main_structure_spectral_character_approximation.top main_structure_spectral_character_approximation.complement_power
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem eval_compatible_with_matrix_transform (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {le_self_pow_one bounded_rat_expr : ι → ℕ} [∀ i, NeZero (le_self_pow_one i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i))
    (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ le_self_pow_one i) (i : ι) :
    E.lift_to_power r (modular_matrix_action E G (modular_linear_combination E G r D H) (fun l => modular_subtraction (X l) (D l)) i) = E.matrix_transformed_family G r X i := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [elliptic_crt_lift.is_zmod_reduction, zmod_val_cast_divisor (P_pow_r_divides_top E hr)]
  simp only [modular_matrix_action, modular_linear_combination, modular_subtraction, map_add, map_sum, map_mul, map_intCast, Nat.cast_add, Nat.cast_mul]
  simp only [map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hx : ∀ l, ((((X l o j - (((D l o j).val : ℕ) : ZMod (le_self_pow_one l))).val : ℕ) : ZMod (E.P ^ r))) =
      E.lift_to_power r (X l) o j - E.lift_to_power r (D l) o j := by
    intro l
    rw [zmod_val_cast_divisor (hX l), map_sub, map_natCast, elliptic_crt_lift.is_zmod_reduction, elliptic_crt_lift.is_zmod_reduction,
      zmod_val_cast_divisor (hX l)]
  simp only [hx, main_structure_spectral_character_approximation.matrix_transformed_family, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end modular_reduction_counting_independence.zmod_crt_matrix_action

end spectral_character_approximation.main_structure_spectral_character_approximation

end
