module

public import Proofs.adelic_height_formula

namespace bounded_height_framework_2.gaussian_theta_transformations

open MeasureTheory MvPolynomial

private lemma zero_set_of_mv_poly_is_measurable {g : ℕ} (P : MvPolynomial (Fin g) ℂ) :
    MeasurableSet {z : Fin g → ℂ | eval z P = 0} :=
  (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).measurableSet

private lemma univariate_zero_set_measure_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    volume {y : ℂ | p.eval y = 0} = 0 :=
  (Polynomial.finite_setOfPred_isRoot hp).measure_zero _

private lemma fin_cons_pi_succ_above_inv {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).1
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).2 : Fin (n + 1) → ℂ) = z := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma mv_poly_zero_set_measure_zero_induction {n : ℕ}
    (ih : ∀ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 → volume {z : Fin n → ℂ | eval z Q = 0} = 0)
    (P : MvPolynomial (Fin (n + 1)) ℂ) (hP : P ≠ 0) :
    volume {z : Fin (n + 1) → ℂ | eval z P = 0} = 0 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with e_def
  have he : MeasurePreserving e volume
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  set Q := finSuccEquiv ℂ n P with def_q
  have hQ : Q ≠ 0 := fun h => hP ((finSuccEquiv ℂ n).injective (h.trans (map_zero _).symm))
  have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  set S : Set (ℂ × (Fin n → ℂ)) := {p | (Q.map (eval p.2)).eval p.1 = 0} with h_s_def_2
  have hpre : {z : Fin (n + 1) → ℂ | eval z P = 0} = e ⁻¹' S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Q, ← eval_eq_eval_mv_eval', e,
      fin_cons_pi_succ_above_inv]
  have hS : MeasurableSet S :=
    e.measurableSet_preimage.mp (hpre ▸ zero_set_of_mv_poly_is_measurable P)
  rw [hpre, he.measure_preimage_equiv, Measure.prod_apply_symm hS]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have hae : ∀ᵐ s ∂(volume : Measure (Fin n → ℂ)), eval s Q.leadingCoeff ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using ih _ hlead
  filter_upwards [hae] with s hs
  have hm : Q.map (eval s) ≠ 0 := by
    intro h
    apply hs
    have h' := congrArg (fun q => q.coeff Q.natDegree) h
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] using h'
  exact univariate_zero_set_measure_zero hm

public theorem zero_set_of_nonzero_polynomial_has_measure_zero : zero_set_of_nonzero_poly_measure_zero := by
  intro g
  induction g with
  | zero =>
    intro P hP
    have hempty : {z : Fin 0 → ℂ | eval z P = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      apply hP
      apply MvPolynomial.funext
      intro x
      rw [Subsingleton.elim x z, hz, map_zero]
    rw [hempty, measure_empty]
  | succ n ih => exact mv_poly_zero_set_measure_zero_induction ih

end bounded_height_framework_2.gaussian_theta_transformations
