import Proofs.schanuel_transfer_props

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace poly_eval_specialization

theorem eval_subst_aeval_commute {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : ring_hom_from_pq (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ring_hom_from_pq, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [ring_hom_from_pq, subst] at hp ⊢ <;> rw [hp]

theorem eval_vanishes_transfer {F γ ι K S : Type} [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
    (c : γ → F) {T : ι → K} (hT : AlgebraicIndependent F T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : ring_hom_from_pq (algebraMap F K ∘ c) T f = 0) : ring_hom_from_pq (algebraMap F S ∘ c) t f = 0 := by
  rw [eval_subst_aeval_commute] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem eval_mod_by_vanishing {γ ι R : Type} [CommRing R] (c : γ → R) (t : ι → R) (θ : R)
    (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h0 : poly_eval_via_split_hom c t θ W = 0) :
    poly_eval_via_split_hom c t θ P = poly_eval_via_split_hom c t θ (P %ₘ W) := by
  conv_lhs => rw [← Polynomial.modByMonic_add_div P W]
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

theorem poly_eval_vanishes_from_coeffs {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, ring_hom_from_pq c t (P.coeff k) = 0) : poly_eval_via_split_hom c t θ P = 0 := by
  rw [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

end poly_eval_specialization

open poly_eval_specialization in
theorem instance_schanuel_height_main : poly_eval_specialization := by
  intro F γ ι K S _ _ _ _ _ c T Θ W P hT hW exists_orthogonal_nilpotent_element h_w_nonneg hP t θ hθ
  have hR := exists_orthogonal_nilpotent_element (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW)
    (by rw [← eval_mod_by_vanishing _ _ _ W P h_w_nonneg]; exact hP)
  rw [eval_mod_by_vanishing _ _ _ W P hθ]
  exact poly_eval_vanishes_from_coeffs _ _ _ _ fun k => eval_vanishes_transfer c hT t (hR k)

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
