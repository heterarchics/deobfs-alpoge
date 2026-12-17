module
public import Proofs.nondegenerate_form_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

variable {F : Type} [Field F]

private theorem aeval_eval_commute_height_conjectures_and_cross_ratio (x : Fin 2 → F) (p : MvPolynomial (Fin 2) F) :
    aeval (algebraMap F (AlgebraicClosure F) ∘ x) p = algebraMap F (AlgebraicClosure F) (eval x p) := by
  rw [aeval_algebraMap_apply, ← coe_aeval_eq_eval]
  rfl

private theorem homogeneous_form_data.lift_of_coprime_form_vanishes_implies_zero {δ : ℕ} (f : homogeneous_form_data F δ) (x : Fin 2 → F)
    (hx : f.lift x = 0) : x = 0 := by
  have house_zero_eq_zero_house_function_and_theta_polynomials := f.coprime (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [aeval_eval_commute_height_conjectures_and_cross_ratio]
    have he : f.lift x e = 0 := by rw [hx]; rfl
    simp only [homogeneous_form_data.lift] at he
    rw [he, map_zero]
  funext e
  have he := congrFun house_zero_eq_zero_house_function_and_theta_polynomials e
  simpa using he

theorem lift_nonvanishing : lift_nonvanishing_2 := fun _ _ _ f x hx hlift => hx (f.lift_of_coprime_form_vanishes_implies_zero x hlift)

end bounded_height_framework.height_conjectures_and_cross_ratio
