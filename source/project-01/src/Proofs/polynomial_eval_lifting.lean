module
public import Proofs.graded_nullstellensatz

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open MvPolynomial

variable {c ι B : Type} [CommRing B]

private theorem eval_rename_sum_inr_eq_aeval (w : ι → B) (P : MvPolynomial ι ℤ) :
    eval_poly_ring_hom c w (rename Sum.inr P) = C (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [eval_poly_ring_hom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, map_mul]; simp [eval_poly_ring_hom]

private theorem eval_X_sum_inl_eq_X (w : ι → B) (a : c) :
    eval_poly_ring_hom c w (X (Sum.inl a)) = X a := by
  simp [eval_poly_ring_hom]

theorem polynomial_torsion_lifting_graded_kernel_cone_2 : polynomial_torsion_lifting_graded_kernel_cone_3 := by
  intro c ι B _ N w hw F
  induction F using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨k, P, hP⟩ := hw b
    refine ⟨k, rename Sum.inr P, ?_⟩
    rw [eval_rename_sum_inr_eq_aeval, ← hP, map_mul, map_pow, map_natCast]
  | add F G hF hG =>
    obtain ⟨k, P, hP⟩ := hF
    obtain ⟨l, Q, hQ⟩ := hG
    refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
    ring
  | mul_X F a hF =>
    obtain ⟨k, P, hP⟩ := hF
    refine ⟨k, P * X (Sum.inl a), ?_⟩
    rw [map_mul, eval_X_sum_inl_eq_X, ← hP, mul_assoc]

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
