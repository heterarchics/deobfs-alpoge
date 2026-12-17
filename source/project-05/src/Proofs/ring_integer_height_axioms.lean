module
public import Proofs.resultant_height_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField IsDedekindDomain

namespace algebraic_integer_norm_height_nonneg

variable {F : Type} [Field F] [NumberField F]

theorem height_one_ideal_log_norm_nonneg (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  have h : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem normalized_log_height_nonneg_algebraic_integer_norm_height_nonneg (g : (𝓞 F)[X]) (x : F) : 0 ≤ normalized_logarithmic_height g x :=
  div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => height_one_ideal_log_norm_nonneg v) (Nat.cast_nonneg _)

theorem nonneg_discr_log_bound_nonneg : 0 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact add_nonneg zero_le_one (Real.log_nonneg h)

theorem fraction_ring_element_as_quotient (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

end algebraic_integer_norm_height_nonneg

theorem height_axioms_hold_squarefree_value_density_3 : algebraic_integer_norm_height_nonneg := fun _ _ _ =>
  ⟨algebraic_integer_norm_height_nonneg.normalized_log_height_nonneg_algebraic_integer_norm_height_nonneg, algebraic_integer_norm_height_nonneg.nonneg_discr_log_bound_nonneg, algebraic_integer_norm_height_nonneg.fraction_ring_element_as_quotient⟩

end bounded_height_framework.squarefree_value_density_3
