module
public import Proofs.derivation_extension_schinzel

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices

namespace derivation_evaluation_formulas

variable {γ ι S : Type} [CommRing S] [Fintype γ] [Fintype ι]

theorem aeval_map_eval (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    D (eval_at_derivation c x P) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k * eval_at_derivation c x (pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [eval_at_derivation]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k h =>
    have hX : ∀ j, eval_at_derivation c x (pderiv j (p * X k)) = eval_at_derivation c x (pderiv j p) * Sum.elim c x k +
        if j = k then eval_at_derivation c x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hj : j = k
      · subst hj; simp [eval_at_derivation, add_comm, mul_comm]
      · simp [eval_at_derivation, Ne.symm hj, hj, add_comm, mul_comm]
    simp only [hX, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, D.leibniz, h]
    have hk : D (eval_at_derivation c x (X k)) = Sum.elim (D ∘ c) (D ∘ x) k := by
      cases k <;> simp [eval_at_derivation]
    have hk' : eval_at_derivation c x (X k) = Sum.elim c x k := by cases k <;> simp [eval_at_derivation]
    rw [hk, hk', smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [← mul_assoc]
    rw [add_comm]; congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem map_aeval_poly_commutes (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    D (poly_eval_via_split_hom c x Θ a) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k *
      poly_eval_via_split_hom c x Θ (a.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      poly_eval_via_split_hom c x Θ (Polynomial.derivative a) * D Θ := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    have hs : ∀ k, (p + q).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        p.sum (fun n b => Polynomial.monomial n (pderiv k b)) + q.sum (fun n b => Polynomial.monomial n (pderiv k b)) :=
      fun k => Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n b b' => by simp)
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, map_add, hs] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n b =>
    have hs : ∀ k, (Polynomial.monomial n b).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        Polynomial.monomial n (pderiv k b) := fun k => Polynomial.sum_monomial_index _ _ (by simp)
    simp only [poly_eval_via_split_hom, hs, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, map_natCast,
      D.leibniz, D.leibniz_pow, aeval_map_eval, smul_eq_mul, nsmul_eq_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    · ring


end derivation_evaluation_formulas

theorem derivation_evaluation_rule_for_multivariate_system : derivation_evaluation_formulas := by
  intro γ σ S _ _ _ _ s r 𝒮 D c t ϑ f hW hW'
  have key := derivation_evaluation_formulas.map_aeval_poly_commutes D c t ϑ 𝒮.W
  rw [hW, D.map_zero] at key
  have hθ : D ϑ = -(∑ k, Sum.elim (D ∘ c) (D ∘ t) k *
      poly_eval_via_split_hom c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
      poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W) := by
    field_simp
    linear_combination -key
  rw [derivation_evaluation_formulas.map_aeval_poly_commutes, hθ]
  simp only [structure_quotient_projection_lift.sc_bound_coefficient]
  field_simp
  ring

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
