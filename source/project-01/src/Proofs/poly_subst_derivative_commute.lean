import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices polynomial_variable_generators
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace vector_substitution_evaluation

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem eval_subst_eq_height_degree_bounds_2 (c : γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = ring_hom_from_pq c x (coeff_in_W_of_sum_mem (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = ring_hom_from_pq c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (ring_hom_from_pq c x).comp (rename (R := ℤ) (Sum.map id (Sum.inl : Fin s ⊕ Fin r → variable_index_type_polynomial_variable_generators s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [ring_hom_from_pq]) fun i => by
      rcases i with g | l
      · simp [ring_hom_from_pq]
      · simp [hw l, coeff_in_W_of_sum_mem, ring_hom_from_pq]
  exact RingHom.congr_fun h Q

theorem pderiv_subst_X [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem pderiv_subst_commute_jacobian_degree_bounds [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := pderiv_subst_X c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end vector_substitution_evaluation

open vector_substitution_evaluation in
theorem rational_function_approximation_existence_witt_vector_valuation_filtration_3 : vector_substitution_evaluation := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact eval_subst_eq_height_degree_bounds_2 c x z.x hx (𝓛.ρ i)
  · simp only [kernel_eval_hom, pair_option_polynomial, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, pderiv_subst_commute_jacobian_degree_bounds, eval_subst_eq_height_degree_bounds_2 c x z.x hx]

end bounded_height_framework_2.witt_vector_valuation_filtration
