module

public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open Polynomial valuation_height_bounds_4.heights_valuations_kahler

private lemma bivariate_swap_coeff_quadratic_field_height_bounds {R : Type*} [CommRing R] (G : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private lemma bivariate_swap_nat_degree_bound {R : Type*} [CommRing R] (G : R[X][X]) (n : ℕ) :
    (Bivariate.swap G).natDegree ≤ n ↔ ∀ i, (G.coeff i).natDegree ≤ n := by
  simp only [natDegree_le_iff_coeff_eq_zero, Polynomial.ext_iff, bivariate_swap_coeff_quadratic_field_height_bounds, coeff_zero]
  exact ⟨fun h i N hN => h N hN i, fun h N hN i => h i N hN⟩

theorem bivariate_swap_properties_instance : bivariate_swap_properties := by
  intro K _ G
  refine ⟨fun n => ?_, Bivariate.swap_swap_apply G, fun h => h.map Bivariate.swap,
    fun x y => ?_⟩
  · rw [bivariate_swap_nat_degree_bound]
    rfl
  · rw [← coe_aevalAeval_eq_evalEval, ← coe_aevalAeval_eq_evalEval, Bivariate.aevalAeval_swap]

end valuation_height_bounds_4.quadratic_field_height_bounds
