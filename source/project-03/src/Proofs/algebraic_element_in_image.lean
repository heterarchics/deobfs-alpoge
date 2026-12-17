module
public import Proofs.adjoin_finite_dimensional

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.Dual.dual_finite_dimensional_adjoin

public theorem algebraic_elements_in_base_range_dual_finite_dimensional_adjoin_3 : algebraic_elements_in_base_range_dual_finite_dimensional_adjoin_2 := by
  intro L K F _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat x hx
  classical
  have h_linear_map_3 : ∀ (N : ℕ) (e : Fin N → K), LinearIndependent L e → LinearIndependent dual_algebraic_closure_Q (ψ ∘ e) := by
    have h := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.1
    have h₁ : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have h₂ : (algebraMap dual_algebraic_closure_Q F).toAlgebra = ‹Algebra dual_algebraic_closure_Q F› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [h₁, h₂] at h
    exact h
  have hint : IsIntegral dual_algebraic_closure_Q (ψ x) := IsIntegral.map_of_comp_eq a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1.symm hx.isIntegral
  obtain ⟨z, hz⟩ : ψ x ∈ Set.range (algebraMap dual_algebraic_closure_Q F) :=
    minpoly.mem_range_of_degree_eq_one dual_algebraic_closure_Q (ψ x)
      (IsAlgClosed.degree_eq_one_of_irreducible dual_algebraic_closure_Q (minpoly.irreducible hint))
  by_contra hxL
  have hind : LinearIndependent L ![(1 : K), x] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one] at hst
      exact ⟨(map_eq_zero_iff _ (algebraMap L K).injective).1 hst, rfl⟩
    · exfalso
      have ht' : algebraMap L K t ≠ 0 := (map_ne_zero _).2 ht
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      have hx' : x = -algebraMap L K s / algebraMap L K t := by
        rw [eq_div_iff ht']
        linear_combination hst
      exact hxL ⟨-(s / t), by rw [hx', map_neg, map_div₀, neg_div]⟩
  have h2 := Fintype.linearIndependent_iff.1 (h_linear_map_3 2 ![1, x] hind) ![z, -1] (by
    simp [Fin.sum_univ_two, hz, Algebra.smul_def])
  exact absurd (h2 1) (by simp)

end bounded_height_framework.gaussian_theta_transformations.Dual.dual_finite_dimensional_adjoin
