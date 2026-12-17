module

public import Proofs.coupling_measure_metric

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_data_field_galois_approximation
open shifted_valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

private theorem shift_meet_integrable_on_nonpositive_reals (F H : filtration_data_field_galois_approximation L) :
    IntegrableOn (fun β => val (shifted_valued_lattice.shift β F.pt) - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt))
      (Iic 0) := by
  have h0 : IntegrableOn (cross_rel F H) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrable_on F H)
  have h1 := h0.comp_neg
  rw [Set.neg_Ici, neg_zero] at h1
  refine h1.congr_fun (fun β _ => ?_) measurableSet_Iic
  have e : shifted_valued_lattice.shift β (shifted_valued_lattice.shift (-β) H.pt) = H.pt := by
    simpa using shift_neg_shift_cancel (-β) H.pt
  simp only [cross_rel]
  rw [← shift_preserves_relation_shift_action_properties β F.pt, e, valued_lattice.rel, inf_comm]

private theorem meet_complement_integrable_on_positive_reals (F H : filtration_data_field_galois_approximation L) :
    IntegrableOn (fun β => val H.pt - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt)) (Ioi 0) :=
  integrable_on H F

theorem dist_squared_difference_integral_formula (F H H' : filtration_data_field_galois_approximation L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ shifted_valued_lattice.shift β F.pt) - val (H'.pt ⊓ shifted_valued_lattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  set k : ℝ → ℝ := fun β =>
      val (H.pt ⊓ shifted_valued_lattice.shift β F.pt) - val (H'.pt ⊓ shifted_valued_lattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0 with hk
  have lo : EqOn k (fun β => (val (shifted_valued_lattice.shift β F.pt) - val (H'.pt ⊓ shifted_valued_lattice.shift β F.pt)) -
      (val (shifted_valued_lattice.shift β F.pt) - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt))) (Iic 0) := by
    intro β hβ
    simp only [hk, ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have hi : EqOn k (fun β => (val H'.pt - val (H'.pt ⊓ shifted_valued_lattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt))) (Ioi 0) := by
    intro β hβ
    simp only [hk, ite_eq_left (mem_Ioi.1 hβ)]
    ring
  have iL := ((shift_meet_integrable_on_nonpositive_reals F H').sub (shift_meet_integrable_on_nonpositive_reals F H)).congr_fun lo.symm
    measurableSet_Iic
  have h_integrable_9 := ((meet_complement_integrable_on_positive_reals F H').sub (meet_complement_integrable_on_positive_reals F H)).congr_fun hi.symm
    measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi iL h_integrable_9, setIntegral_congr_fun measurableSet_Iic lo,
    setIntegral_congr_fun measurableSet_Ioi hi,
    integral_sub (shift_meet_integrable_on_nonpositive_reals F H') (shift_meet_integrable_on_nonpositive_reals F H),
    integral_sub (meet_complement_integrable_on_positive_reals F H') (meet_complement_integrable_on_positive_reals F H)]
  have e := dist_half_integral_decomposition F H
  have e' := dist_half_integral_decomposition F H'
  linarith

end filtration_data_field_galois_approximation
end entropy_decomposition_determinant
