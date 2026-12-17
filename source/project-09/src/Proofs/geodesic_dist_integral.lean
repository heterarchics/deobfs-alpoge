module

public import Proofs.coupling_measure_metric_space

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace shift_admissible_point
open shifted_valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

private theorem integrable_shift_minus_meet (F H : shift_admissible_point L) :
    IntegrableOn (fun β => val (shifted_valued_lattice.shift β F.pt) - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt)) (Iic 0) := by
  have h : IntegrableOn (cross_rel F H) (Ioi (-0)) := by rw [neg_zero]; exact integrable_on_positive_reals_of_pair_function F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back : shifted_valued_lattice.shift β (shifted_valued_lattice.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, shift_zero_is_id]
  dsimp only
  rw [cross_rel, ← rel_shift_invariant_shift_action_properties β, back, valued_lattice.rel, inf_comm]

theorem dist_squared_difference_integral (F H H' : shift_admissible_point L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ shifted_valued_lattice.shift β F.pt) - val (H'.pt ⊓ shifted_valued_lattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  have high : ∀ H : shift_admissible_point L, IntegrableOn (fun β => val H.pt - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt)) (Ioi 0) :=
    fun H => integrable_on_positive_reals_of_pair_function H F
  have e₁ : EqOn (fun β => (val (shifted_valued_lattice.shift β F.pt) - val (H'.pt ⊓ shifted_valued_lattice.shift β F.pt)) -
      (val (shifted_valued_lattice.shift β F.pt) - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ shifted_valued_lattice.shift β F.pt) - val (H'.pt ⊓ shifted_valued_lattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂ : EqOn (fun β => (val H'.pt - val (H'.pt ⊓ shifted_valued_lattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ shifted_valued_lattice.shift β F.pt) - val (H'.pt ⊓ shifted_valued_lattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((integrable_shift_minus_meet F H').sub (integrable_shift_minus_meet F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (integrable_shift_minus_meet F H') (integrable_shift_minus_meet F H), integral_sub (high H') (high H), sub_div,
    dist_squared_integral_decomposition, dist_squared_integral_decomposition]
  ring

end shift_admissible_point
end entropy_decomposition_determinant
