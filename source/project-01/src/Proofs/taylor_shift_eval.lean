module

public import Proofs.frobenius_det_vanishing

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

private noncomputable def taylor_shift_eval {σ T : Type} [CommRing T] (P : MvPolynomial σ T)
    (a : σ → T) : MvPolynomial Unit (MvPolynomial σ T) :=
  eval₂ (C.comp C) (fun i => C (X i) + X () * C (C (a i))) P

private lemma taylor_shift_ring_hom_commutes {σ T S : Type} [CommRing T] [CommRing S] (P : MvPolynomial σ T)
    (a : σ → T) (φ : MvPolynomial Unit (MvPolynomial σ T) →+* S) :
    φ (taylor_shift_eval P a) =
      eval₂ ((φ.comp C).comp C) (fun i => φ (C (X i)) + φ (X ()) * φ (C (C (a i)))) P := by
  rw [taylor_shift_eval, eval₂_comp_left]
  congr 1
  funext i
  simp

theorem opaque_prop_implication_holds : theta_product_level_operator := by
  intro h_sum_elim_eq k T σ _ _ _ _ P a hP S _ x t z
  have key : taylor_shift_eval P a = C P := by
    refine h_sum_elim_eq k (MvPolynomial σ T) Unit _ _ fun w => ?_
    have hC : (eval fun i => algebraMap k (MvPolynomial σ T) (w i)).comp C = RingHom.id _ :=
      RingHom.ext fun _ => eval_C _
    have hw := hP (w ())
    rw [aeval_def, algebraMap_eq] at hw
    rw [taylor_shift_ring_hom_commutes, eval_C, hC, RingHom.id_comp]
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_apply] using hw
  have h := congrArg (eval₂Hom (eval₂Hom x t) fun _ => z) key
  rw [taylor_shift_ring_hom_commutes] at h
  simpa using h

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
