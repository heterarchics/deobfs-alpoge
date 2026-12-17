import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices polynomial_variable_generators
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace polynomial_subst_rename_commute

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev var_selector : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ variable_index_type_polynomial_variable_generators s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem subst_add_x (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem subst_mul_x (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem eval_subst_eq_height_degree_bounds_2 (c : γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => ring_hom_from_pq c x (coeff_in_W_of_sum_mem l)) (subst c P) =
      ring_hom_from_pq c x (rename var_selector (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, ring_hom_from_pq]
  | add p q hp hq => simp only [subst_add_x, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [subst_mul_x, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, ring_hom_from_pq, coeff_in_W_of_sum_mem, var_selector]

theorem pderiv_subst_rename_commute (c : γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => ring_hom_from_pq c x (coeff_in_W_of_sum_mem l)) (pderiv (Sum.inr j) (subst c P)) =
      ring_hom_from_pq c x (rename var_selector (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst_add_x, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => ring_hom_from_pq c x (coeff_in_W_of_sum_mem l)) (pderiv (Sum.inr j) (subst c (X v))) =
        ring_hom_from_pq c x (rename var_selector (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, ring_hom_from_pq, coeff_in_W_of_sum_mem, var_selector, pderiv_X, Pi.single_apply]
    simp only [subst_mul_x, map_mul, pderiv_mul, map_add, hp, hX, eval_subst_eq_height_degree_bounds_2]

end polynomial_subst_rename_commute

open polynomial_subst_rename_commute in
theorem eval_substitution_commutes_witt_vector_valuation_filtration_3_3 : polynomial_subst_rename_commute := by
  intro s r φ R _ 𝓛 c x
  simp only [det_ratio_def, labeled_matrix_polynomial]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact pderiv_subst_rename_commute c x j (𝓛.ρ i)

end bounded_height_framework_2.witt_vector_valuation_filtration
